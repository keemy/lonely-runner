module

public import LonelyRunner.Sieve.FlagDispatch
public import LonelyRunner.Sieve.StagedCells
public import LonelyRunner.Sieve.SchurShapeWCerts17
public import LonelyRunner.Sieve.RelationCaps
public import LonelyRunner.Sieve.RelationRankSchur
public import LonelyRunner.Sieve.ProductBoundExt

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 18` (`n = 17`) Certificates

Generated deterministically by `scripts/emit_multirank_w_certs.py`.
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 2048,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 655.0000`
- **Track `P` (pure-kernel, zero `GenumCaps`):** `100` primes `[19..617]`, `ln(D · ∏ Q) = 555.1021 > B_tgt = 536.5000` across `10` `W`-intervals.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.EighteenWCerts.TrackP

open scoped BigOperators Matrix
open LonelyRunner.FlagDispatch
open LonelyRunner.WeightedRounding
open LonelyRunner.SchurShapeW
open LonelyRunner.SchurShapeWCerts
open LonelyRunner.RppWSlice
open LonelyRunner.RelationCaps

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

/-! ## §3  Track `P` (Pure-Kernel, Zero `GenumCaps`, `100` primes, `B_tgt = 536.5000`) -/

def B_tgt_seventeen_W_P : ℚ := 1073 / 2
def primes_seventeen_W_P : List ℕ := [
  19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
  269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
  461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 547, 557, 571, 593, 599,
  601, 607, 613, 617
]
def NQ_seventeen_W_P : ℕ := 976292748931883475523565218875212709483665545666724845544380131328612277923022436321118686377877859730790575088561896880065695791245737758868641057759074992505689333538917872489351435483528723985188425812882315209960814116190736840711
def modulus_seventeen_W_P : ℕ := 11961773070173179994148846717311636167644146345239672821572676020269676496059572415191063213986490228107981515723081615429816120601332677998720718713518048986177907079958871114028931231888709973160285038281629217708090285146956793549232942640

theorem primes_seventeen_W_P_primeCert_ok :
    StagedCells.checkPrimeCert 12252240 B_tgt_seventeen_W_P primes_seventeen_W_P
      537 0 0 1 modulus_seventeen_W_P = true := by
  decide +kernel

private theorem mod_seventeen_W_P_eq : 12252240 * NQ_seventeen_W_P = modulus_seventeen_W_P := by
  decide +kernel

def B_mid0_seventeen_W_P : ℚ := 619

def chain_17_P_m0_r0 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 400, 3 / 200, 39 / 2000, 49 / 2000, 7 / 200, 21 / 500, 49 / 1000, 123 / 2000, 5 / 72, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [4271 / 100000000, 9113 / 50000000, 52923 / 100000000, 14113 / 20000000, 94087 / 100000000, 21893 / 12500000, 116763 / 50000000, 38921 / 12500000, 207579 / 50000000, 69193 / 12500000, 559751 / 50000000, 377891 / 20000000, 1703533 / 50000000, 67771 / 1000000, 7869583 / 50000000, 48143333 / 100000000],
        B' := 33611 / 50,
        cert := { m := 1344, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 11), .pdd (1080000) { m := 1370, r := 0, t := 1 } 686 0 0 1),
        ((5, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 9), .pdd (17200000) { m := 1370, r := 0, t := 1 } 686 8 107 1000),
        ((6, 10), .pdd (5320000) { m := 1370, r := 0, t := 1 } 686 0 0 1),
        ((6, 11), .pdd (2080000) { m := 1370, r := 0, t := 1 } 686 0 0 1),
        ((7, 8), .pdd (186000000) { m := 1370, r := 1 / 5, t := 2 } 686 8 107 1000),
        ((7, 9), .pdd (40900000) { m := 1370, r := 0, t := 1 } 686 0 0 1),
        ((7, 10), .pdd (12600000) { m := 1370, r := 0, t := 1 } 686 0 0 1),
        ((8, 8), .pdd (431000000) { m := 1370, r := 0, t := 1 } 686 0 0 1),
        ((8, 9), .pdd (94900000) { m := 1370, r := 0, t := 1 } 686 0 0 1),
        ((9, 7), .pdd (5510000000) { m := 1370, r := 0, t := 1 } 686 0 0 1),
        ((9, 8), .pdd (729000000) { m := 1370, r := 0, t := 1 } 686 0 0 1)
      ]
    },
    {
      lamPrev := 33756000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 3 / 200, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 23 / 400, 123 / 2000, 3 / 40, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [4271 / 100000000, 1989 / 6250000, 49709 / 100000000, 66279 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 329051 / 50000000, 87747 / 10000000, 377891 / 20000000, 1703533 / 50000000, 67771 / 1000000, 7869583 / 50000000, 48143333 / 100000000],
        B' := 66327 / 100,
        cert := { m := 1326, r := 27 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 10), .pdd (718000) { m := 1344, r := 0, t := 1 } 673 0 0 1),
        ((5, 11), .pdd (308000) { m := 1344, r := 0, t := 1 } 673 0 0 1),
        ((5, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 9), .pdd (4800000) { m := 1344, r := 0, t := 1 } 673 0 0 1),
        ((6, 10), .pdd (1670000) { m := 1344, r := 0, t := 1 } 673 0 0 1),
        ((6, 11), .pdd (716000) { m := 1344, r := 0, t := 1 } 673 0 0 1),
        ((7, 8), .pdd (38400000) { m := 1344, r := 0, t := 1 } 673 0 0 1),
        ((7, 9), .pdd (9810000) { m := 1344, r := 0, t := 1 } 673 0 0 1),
        ((7, 10), .pdd (3410000) { m := 1344, r := 0, t := 1 } 673 0 0 1),
        ((8, 7), .pdd (514000000) { m := 1344, r := 2 / 5, t := 2 } 673 8 97 1000),
        ((8, 8), .pdd (83000000) { m := 1344, r := 0, t := 1 } 673 0 0 1),
        ((8, 9), .pdd (21200000) { m := 1344, r := 0, t := 1 } 673 0 0 1),
        ((10, 6), .pdd (28600000000) { m := 1344, r := 2 / 5, t := 2 } 673 4 19 100),
        ((10, 7), .pdd (2210000000) { m := 1344, r := 0, t := 1 } 673 0 0 1)
      ]
    },
    {
      lamPrev := 11771000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 3 / 200, 47 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 129 / 2000, 157 / 2000, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [4271 / 100000000, 287 / 781250, 24491 / 50000000, 13713 / 12500000, 4571 / 3125000, 19503 / 10000000, 260041 / 100000000, 173361 / 50000000, 57787 / 12500000, 123279 / 20000000, 821861 / 100000000, 377891 / 20000000, 1703533 / 50000000, 67771 / 1000000, 7869583 / 50000000, 48143333 / 100000000],
        B' := 16437 / 25,
        cert := { m := 1314, r := 24 / 25, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 11), .pdd (70000) { m := 1326, r := 0, t := 1 } 664 1 7 10),
        ((4, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((8, 7), .pdd (161000000) { m := 1326, r := 0, t := 1 } 664 0 0 1),
        ((8, 8), .pdd (29900000) { m := 1326, r := 0, t := 1 } 664 0 0 1),
        ((8, 9), .pdd (8500000) { m := 1326, r := 0, t := 1 } 664 0 0 1),
        ((9, 6), .pdd (4720000000) { m := 1326, r := 1 / 2, t := 2 } 664 16 45 1000),
        ((9, 7), .pdd (444000000) { m := 1326, r := 0, t := 1 } 664 0 0 1),
        ((9, 8), .pdd (82300000) { m := 1326, r := 0, t := 1 } 664 0 0 1),
        ((10, 6), .pdd (7610000000) { m := 1326, r := 0, t := 1 } 664 0 0 1),
        ((10, 7), .pdd (715000000) { m := 1326, r := 0, t := 1 } 664 0 0 1)
      ]
    },
    {
      lamPrev := 5956400000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 11 / 1000, 3 / 200, 49 / 2000, 67 / 2000, 89 / 2000, 101 / 2000, 123 / 2000, 147 / 2000, 157 / 2000, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [4899 / 100000000, 36467 / 100000000, 48623 / 100000000, 13713 / 12500000, 4571 / 3125000, 19503 / 10000000, 260041 / 100000000, 173361 / 50000000, 57787 / 12500000, 123279 / 20000000, 821861 / 100000000, 377891 / 20000000, 1703533 / 50000000, 67771 / 1000000, 7869583 / 50000000, 48143333 / 100000000],
        B' := 16411 / 25,
        cert := { m := 1312, r := 22 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 11), .pdd (45300) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((4, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 9), .pdd (545000) { m := 1314, r := 9 / 10, t := 2 } 658 1 52 100),
        ((5, 10), .pdd (216000) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((5, 11), .pdd (103000) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((5, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 8), .pdd (3620000) { m := 1314, r := 9 / 10, t := 2 } 658 1 5 10),
        ((6, 9), .pdd (1100000) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((6, 10), .pdd (436000) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((6, 11), .pdd (208000) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((7, 7), .pdd (44700000) { m := 1314, r := 9 / 10, t := 2 } 658 1 5 10),
        ((7, 8), .pdd (9070000) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((7, 9), .pdd (2750000) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((7, 10), .pdd (1090000) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((9, 6), .pdd (1475000000) { m := 1314, r := 24 / 25, t := 6 } 658 64 81 10000),
        ((9, 7), .pdd (157000000) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((9, 8), .pdd (31900000) { m := 1314, r := 0, t := 1 } 658 0 0 1)
      ]
    },
    {
      lamPrev := 5269800000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 11 / 1000, 31 / 2000, 49 / 2000, 69 / 2000, 23 / 500, 13 / 250, 123 / 2000, 3 / 40, 157 / 2000, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [4899 / 100000000, 39081 / 100000000, 52109 / 100000000, 54739 / 50000000, 145971 / 100000000, 48657 / 25000000, 51901 / 20000000, 346007 / 100000000, 461343 / 100000000, 4921 / 800000, 820167 / 100000000, 377891 / 20000000, 1703533 / 50000000, 67771 / 1000000, 7869583 / 50000000, 48143333 / 100000000],
        B' := 3277 / 5,
        cert := { m := 1310, r := 4 / 5, t := 4 }
      },
      closures := [
        ((3, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 9), .pdd (476000) { m := 1312, r := 22 / 25, t := 2 } 657 2 28 100),
        ((5, 10), .pdd (190000) { m := 1312, r := 0, t := 1 } 657 0 0 1),
        ((5, 11), .pdd (91700) { m := 1312, r := 0, t := 1 } 657 0 0 1),
        ((5, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 8), .pdd (3070000) { m := 1312, r := 4 / 5, t := 4 } 657 4 14 100),
        ((6, 9), .pdd (942000) { m := 1312, r := 0, t := 1 } 657 0 0 1),
        ((6, 10), .pdd (377000) { m := 1312, r := 0, t := 1 } 657 0 0 1),
        ((6, 11), .pdd (182000) { m := 1312, r := 0, t := 1 } 657 0 0 1),
        ((7, 7), .pdd (37200000) { m := 1312, r := 22 / 25, t := 2 } 657 2 28 100),
        ((7, 8), .pdd (7670000) { m := 1312, r := 0, t := 1 } 657 0 0 1),
        ((7, 9), .pdd (2350000) { m := 1312, r := 0, t := 1 } 657 0 0 1),
        ((7, 10), .pdd (942000) { m := 1312, r := 0, t := 1 } 657 0 0 1),
        ((9, 6), .pdd (1210000000) { m := 1312, r := 4 / 5, t := 4 } 657 4 14 100),
        ((9, 7), .pdd (132000000) { m := 1312, r := 0, t := 1 } 657 0 0 1),
        ((9, 8), .pdd (27200000) { m := 1312, r := 0, t := 1 } 657 0 0 1)
      ]
    },
    {
      lamPrev := 4664700000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 11 / 1000, 2 / 125, 49 / 2000, 71 / 2000, 47 / 1000, 107 / 2000, 123 / 2000, 153 / 2000, 157 / 2000, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [639 / 10000000, 4113 / 10000000, 1097 / 2000000, 10923 / 10000000, 2913 / 2000000, 971 / 500000, 12947 / 5000000, 17263 / 5000000, 9207 / 2000000, 3069 / 500000, 81841 / 10000000, 37789 / 2000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 32621 / 50,
        cert := { m := 1304, r := 21 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 9), .pdd (416000) { m := 1310, r := 4 / 5, t := 4 } 656 8 75 1000),
        ((5, 10), .pdd (168000) { m := 1310, r := 0, t := 1 } 656 0 0 1),
        ((5, 11), .pdd (81500) { m := 1310, r := 0, t := 1 } 656 0 0 1),
        ((5, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 8), .pdd (2660000) { m := 1310, r := 4 / 5, t := 2 } 656 2 3 10),
        ((6, 9), .pdd (827000) { m := 1310, r := 0, t := 1 } 656 0 0 1),
        ((6, 10), .pdd (334000) { m := 1310, r := 0, t := 1 } 656 0 0 1),
        ((6, 11), .pdd (162000) { m := 1310, r := 0, t := 1 } 656 0 0 1),
        ((7, 7), .pdd (31000000) { m := 1310, r := 4 / 5, t := 4 } 656 16 37 1000),
        ((7, 8), .pdd (6490000) { m := 1310, r := 0, t := 1 } 656 0 0 1),
        ((7, 9), .pdd (2020000) { m := 1310, r := 0, t := 1 } 656 0 0 1),
        ((7, 10), .pdd (815000) { m := 1310, r := 0, t := 1 } 656 0 0 1),
        ((9, 6), .pdd (992000000) { m := 1310, r := 4 / 5, t := 2 } 656 2 3 10),
        ((9, 7), .pdd (111000000) { m := 1310, r := 0, t := 1 } 656 0 0 1),
        ((9, 8), .pdd (23200000) { m := 1310, r := 0, t := 1 } 656 0 0 1)
      ]
    },
    {
      lamPrev := 3285200000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 7 / 400, 49 / 2000, 19 / 500, 49 / 1000, 57 / 1000, 123 / 2000, 157 / 2000, 157 / 2000, 9 / 100, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [809 / 10000000, 4029 / 10000000, 7409 / 10000000, 5779 / 5000000, 15411 / 10000000, 20549 / 10000000, 27399 / 10000000, 36533 / 10000000, 48711 / 10000000, 64949 / 10000000, 86599 / 10000000, 16981 / 1000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 6451 / 10,
        cert := { m := 1290, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 9), .pdd (290000) { m := 1304, r := 4 / 5, t := 2 } 653 1 58 100),
        ((5, 10), .pdd (120000) { m := 1304, r := 0, t := 1 } 653 0 0 1),
        ((5, 11), .pdd (59600) { m := 1304, r := 0, t := 1 } 653 0 0 1),
        ((5, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 8), .pdd (1850000) { m := 1304, r := 0, t := 1 } 653 1 5 10),
        ((6, 9), .pdd (595000) { m := 1304, r := 0, t := 1 } 653 0 0 1),
        ((6, 10), .pdd (247000) { m := 1304, r := 0, t := 1 } 653 0 0 1),
        ((6, 11), .pdd (123000) { m := 1304, r := 0, t := 1 } 653 0 0 1),
        ((7, 7), .pdd (19200000) { m := 1304, r := 4 / 5, t := 2 } 653 1 58 100),
        ((7, 8), .pdd (4210000) { m := 1304, r := 0, t := 1 } 653 0 0 1),
        ((7, 9), .pdd (1360000) { m := 1304, r := 0, t := 1 } 653 0 0 1),
        ((7, 10), .pdd (563000) { m := 1304, r := 0, t := 1 } 653 0 0 1),
        ((9, 6), .pdd (621000000) { m := 1304, r := 0, t := 1 } 653 0 0 1),
        ((9, 7), .pdd (73800000) { m := 1304, r := 0, t := 1 } 653 0 0 1),
        ((9, 8), .pdd (16200000) { m := 1304, r := 0, t := 1 } 653 0 0 1),
        ((11, 5), .pdd (82300000000) { m := 1304, r := 4 / 5, t := 4 } 653 4 145 1000),
        ((11, 6), .pdd (3340000000) { m := 1304, r := 0, t := 1 } 653 0 0 1)
      ]
    },
    {
      lamPrev := 1388600000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 23 / 2000, 39 / 2000, 7 / 250, 39 / 1000, 49 / 1000, 123 / 2000, 27 / 400, 157 / 2000, 159 / 2000, 51 / 500, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [809 / 10000000, 4479 / 10000000, 9177 / 10000000, 3059 / 2500000, 3263 / 2000000, 10877 / 5000000, 14503 / 5000000, 1547 / 400000, 51567 / 10000000, 68757 / 10000000, 51641 / 5000000, 13771 / 1000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 63927 / 100,
        cert := { m := 1278, r := 27 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 10), .pdd (32100) { m := 1290, r := 0, t := 1 } 646 2 45 100),
        ((4, 11), .pdd (16800) { m := 1290, r := 0, t := 1 } 646 0 0 1),
        ((4, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 9), .pdd (153000) { m := 1290, r := 0, t := 1 } 646 0 0 1),
        ((5, 10), .pdd (67700) { m := 1290, r := 0, t := 1 } 646 0 0 1),
        ((5, 11), .pdd (35400) { m := 1290, r := 0, t := 1 } 646 0 0 1),
        ((5, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((7, 7), .pdd (7210000) { m := 1290, r := 0, t := 1 } 646 0 0 1),
        ((7, 8), .pdd (1770000) { m := 1290, r := 0, t := 1 } 646 0 0 1),
        ((7, 9), .pdd (621000) { m := 1290, r := 0, t := 1 } 646 0 0 1),
        ((7, 10), .pdd (275000) { m := 1290, r := 0, t := 1 } 646 0 0 1),
        ((8, 6), .pdd (125000000) { m := 1290, r := 1 / 5, t := 2 } 646 16 56 1000),
        ((8, 7), .pdd (17400000) { m := 1290, r := 0, t := 1 } 646 0 0 1),
        ((8, 8), .pdd (4270000) { m := 1290, r := 0, t := 1 } 646 0 0 1),
        ((8, 9), .pdd (1500000) { m := 1290, r := 0, t := 1 } 646 0 0 1),
        ((10, 5), .pdd (13300000000) { m := 1290, r := 0, t := 1 } 646 8 11 100),
        ((10, 6), .pdd (686000000) { m := 1290, r := 0, t := 1 } 646 0 0 1),
        ((10, 7), .pdd (95500000) { m := 1290, r := 0, t := 1 } 646 0 0 1),
        ((11, 5), .pdd (15500000000) { m := 1290, r := 0, t := 1 } 646 1 9 10),
        ((11, 6), .pdd (796000000) { m := 1290, r := 0, t := 1 } 646 0 0 1)
      ]
    },
    {
      lamPrev := 699630000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 29 / 2000, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 39 / 500, 157 / 2000, 23 / 250, 51 / 500, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [999 / 10000000, 6089 / 10000000, 8119 / 10000000, 3237 / 2500000, 3453 / 2000000, 23021 / 10000000, 6139 / 2000000, 40927 / 10000000, 5457 / 1000000, 72761 / 10000000, 19403 / 2000000, 64677 / 5000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 63361 / 100,
        cert := { m := 1267, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 10), .pdd (18300) { m := 1278, r := 0, t := 1 } 640 0 0 1),
        ((4, 11), .pdd (9970) { m := 1278, r := 0, t := 1 } 640 0 0 1),
        ((4, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((8, 6), .pdd (39000000) { m := 1278, r := 1 / 2, t := 2 } 640 8 9 100),
        ((8, 7), .pdd (6160000) { m := 1278, r := 0, t := 1 } 640 0 0 1),
        ((8, 8), .pdd (1660000) { m := 1278, r := 0, t := 1 } 640 0 0 1),
        ((8, 9), .pdd (621000) { m := 1278, r := 0, t := 1 } 640 0 0 1),
        ((10, 5), .pdd (3100000000) { m := 1278, r := 1 / 2, t := 2 } 640 4 18 100),
        ((10, 6), .pdd (193000000) { m := 1278, r := 0, t := 1 } 640 0 0 1),
        ((10, 7), .pdd (30500000) { m := 1278, r := 0, t := 1 } 640 0 0 1)
      ]
    },
    {
      lamPrev := 359260000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 3 / 200, 39 / 2000, 31 / 1000, 89 / 2000, 7 / 125, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500, 51 / 500, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [1959 / 10000000, 5677 / 10000000, 757 / 1000000, 3237 / 2500000, 3453 / 2000000, 23021 / 10000000, 6139 / 2000000, 40927 / 10000000, 5457 / 1000000, 72761 / 10000000, 19403 / 2000000, 64677 / 5000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 62907 / 100,
        cert := { m := 1258, r := 7 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (119000) { m := 1267, r := 0, t := 1 } 634 1 39 100),
        ((5, 9), .pdd (47700) { m := 1267, r := 0, t := 1 } 634 0 0 1),
        ((5, 10), .pdd (23400) { m := 1267, r := 0, t := 1 } 634 0 0 1),
        ((5, 11), .pdd (13300) { m := 1267, r := 0, t := 1 } 634 0 0 1),
        ((5, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (830000) { m := 1267, r := 0, t := 1 } 634 1 39 100),
        ((6, 8), .pdd (244000) { m := 1267, r := 0, t := 1 } 634 0 0 1),
        ((6, 9), .pdd (97500) { m := 1267, r := 0, t := 1 } 634 0 0 1),
        ((6, 10), .pdd (48000) { m := 1267, r := 0, t := 1 } 634 0 0 1),
        ((6, 11), .pdd (27300) { m := 1267, r := 0, t := 1 } 634 0 0 1),
        ((8, 6), .pdd (18300000) { m := 1267, r := 0, t := 1 } 634 0 0 1),
        ((8, 7), .pdd (3280000) { m := 1267, r := 0, t := 1 } 634 0 0 1),
        ((8, 8), .pdd (963000) { m := 1267, r := 0, t := 1 } 634 0 0 1),
        ((8, 9), .pdd (385000) { m := 1267, r := 0, t := 1 } 634 0 0 1),
        ((10, 5), .pdd (861000000) { m := 1267, r := 0, t := 1 } 634 0 0 1),
        ((10, 6), .pdd (64400000) { m := 1267, r := 0, t := 1 } 634 0 0 1),
        ((10, 7), .pdd (11500000) { m := 1267, r := 0, t := 1 } 634 0 0 1)
      ]
    },
    {
      lamPrev := 210750000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 41 / 2000, 33 / 1000, 189 / 4000, 23 / 400, 17 / 250, 157 / 2000, 11 / 125, 51 / 500, 51 / 500, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [2249 / 10000000, 6239 / 10000000, 8319 / 10000000, 6453 / 5000000, 2151 / 1250000, 717 / 312500, 30593 / 10000000, 40791 / 10000000, 13597 / 2500000, 36259 / 5000000, 96691 / 10000000, 64461 / 5000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 12531 / 20,
        cert := { m := 1253, r := 1 / 10, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (2280) { m := 1258, r := 0, t := 1 } 630 2 46 100),
        ((3, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (15700) { m := 1258, r := 0, t := 1 } 630 4 23 100),
        ((4, 10), .pdd (8020) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((4, 11), .pdd (4710) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((4, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (70300) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((5, 9), .pdd (29700) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((5, 10), .pdd (15200) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((5, 11), .pdd (8930) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((5, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (480000) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((6, 8), .pdd (151000) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((6, 9), .pdd (63800) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((6, 10), .pdd (32700) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((6, 11), .pdd (19200) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((7, 6), .pdd (5030000) { m := 1258, r := 1 / 10, t := 2 } 630 64 145 10000),
        ((7, 7), .pdd (993000) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((7, 8), .pdd (313000) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((7, 9), .pdd (132000) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((7, 10), .pdd (67600) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((9, 5), .pdd (240000000) { m := 1258, r := 0, t := 1 } 630 16 58 1000),
        ((9, 6), .pdd (20800000) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((9, 7), .pdd (4100000) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((9, 8), .pdd (1290000) { m := 1258, r := 0, t := 1 } 630 0 0 1)
      ]
    },
    {
      lamPrev := 156620000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 9 / 400, 9 / 250, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 51 / 500, 233 / 2000, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [2249 / 10000000, 6749 / 10000000, 10617 / 10000000, 14157 / 10000000, 4719 / 2500000, 25169 / 10000000, 33559 / 10000000, 22373 / 5000000, 29831 / 5000000, 1591 / 200000, 106067 / 10000000, 141423 / 10000000, 4557 / 156250, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 12361 / 20,
        cert := { m := 1236, r := 1 / 10, t := 2 }
      },
      closures := [
        ((3, 11), .pdd (1760) { m := 1253, r := 0, t := 1 } 627 1 45 100),
        ((3, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (11300) { m := 1253, r := 0, t := 1 } 627 4 11 100),
        ((4, 10), .pdd (5920) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((4, 11), .pdd (3540) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((4, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((7, 6), .pdd (3560000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((7, 7), .pdd (742000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((7, 8), .pdd (243000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((7, 9), .pdd (106000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((7, 10), .pdd (55400) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((9, 5), .pdd (128000000) { m := 1253, r := 0, t := 1 } 627 2 225 1000),
        ((9, 6), .pdd (12100000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((9, 7), .pdd (2520000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((9, 8), .pdd (824000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((12, 4), .pdd (64300000000) { m := 1253, r := 0, t := 1 } 627 4 11 100),
        ((12, 5), .pdd (1230000000) { m := 1253, r := 0, t := 1 } 627 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_m0_r0_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid0_seventeen_W_P none caps_17_w17_2 chain_17_P_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_seventeen_W_P_m0
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_seventeen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_seventeen_W_P primes_seventeen_W_P
    537 0 0 1 modulus_seventeen_W_P primes_seventeen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_P.toFinset, q) = NQ_seventeen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_P_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 17) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_seventeen_W_P) (Q := primes_seventeen_W_P.toFinset) (facs := facsBase17)
    (tab := GcdShiftGen.dmaxTable 17) (Mn := StagedCells.sharpM_17)
    (B_mid := B_mid0_seventeen_W_P) (H0 := 1522) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_17_ok hdvd GcdShiftGen.checkDmaxTable_17_ok sharpM_17_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_17_w17_2 chain_17_P_m0_r0
    rfl (by norm_num [chain_17_P_m0_r0]) rfl (by norm_num [chain_17_P_m0_r0])
    (fun k₀ hmax => h0_shape_seventeen_1522 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_17_P_m0_r0, caps_17_w17_2] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w17_2_ok j hj1 hjle R hR0
        (by simpa [caps_17_w17_2] using hRle) (by simpa [caps_17_w17_2] using hcap_ne) s hs)
    chain_17_P_m0_r0_ok

def B_mid1_seventeen_W_P : ℚ := 615

def chain_17_P_m1_r0 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 400, 3 / 200, 39 / 2000, 57 / 2000, 39 / 1000, 49 / 1000, 107 / 2000, 123 / 2000, 29 / 400, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [4271 / 100000000, 9113 / 50000000, 3471 / 6250000, 74049 / 100000000, 140747 / 100000000, 187663 / 100000000, 125109 / 50000000, 2669 / 800000, 222417 / 50000000, 74139 / 12500000, 59127 / 6250000, 377891 / 20000000, 1703533 / 50000000, 67771 / 1000000, 7869583 / 50000000, 48143333 / 100000000],
        B' := 16662 / 25,
        cert := { m := 1332, r := 24 / 25, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((5, 10), .pdd (1760) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 11), .pdd (1370) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((6, 9), .pdd (4860) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 10), .pdd (3530) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 11), .pdd (2750) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 8), .pdd (15200) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 9), .pdd (9940) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 10), .pdd (7220) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 7), .pdd (72200) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 8), .pdd (40200) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 9), .pdd (26300) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 7), .pdd (156000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 8), .pdd (86900) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((10, 6), .pdd (672000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((10, 7), .pdd (286000) { m := 1238, r := 0, t := 1 } 619 0 0 1)
      ]
    },
    {
      lamPrev := 17171000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 21 / 2000, 3 / 200, 49 / 2000, 31 / 1000, 83 / 2000, 49 / 1000, 123 / 2000, 143 / 2000, 157 / 2000, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [4271 / 100000000, 287 / 781250, 24491 / 50000000, 13713 / 12500000, 4571 / 3125000, 19503 / 10000000, 260041 / 100000000, 173361 / 50000000, 57787 / 12500000, 123279 / 20000000, 821861 / 100000000, 377891 / 20000000, 1703533 / 50000000, 67771 / 1000000, 7869583 / 50000000, 48143333 / 100000000],
        B' := 16437 / 25,
        cert := { m := 1314, r := 24 / 25, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 1230, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 11), .pdd (821) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((5, 10), .pdd (2920) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 11), .pdd (2140) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((6, 8), .pdd (14800) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 9), .pdd (8820) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 10), .pdd (5950) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 11), .pdd (4370) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 7), .pdd (124000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 8), .pdd (61600) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 9), .pdd (36800) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 6), .pdd (678000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 7), .pdd (247000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 8), .pdd (122000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((10, 6), .pdd (1510000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((10, 7), .pdd (550000) { m := 1238, r := 0, t := 1 } 619 0 0 1)
      ]
    },
    {
      lamPrev := 5956400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 3 / 200, 49 / 2000, 3 / 80, 49 / 1000, 29 / 500, 123 / 2000, 157 / 2000, 157 / 2000, 191 / 2000, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [4271 / 100000000, 287 / 781250, 24491 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 1059909 / 100000000, 1413213 / 100000000, 1703533 / 50000000, 67771 / 1000000, 7869583 / 50000000, 48143333 / 100000000],
        B' := 1303 / 2,
        cert := { m := 1303, r := 0, t := 1 }
      },
      closures := [
        ((2, 14), .dmax { m := 1230, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1230, r := 0, t := 1 }),
        ((5, 9), .pdd (4400) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 10), .pdd (2870) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 11), .pdd (2050) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((6, 8), .pdd (15400) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 9), .pdd (8830) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 10), .pdd (5760) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 11), .pdd (4110) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 7), .pdd (72000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 8), .pdd (33700) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 9), .pdd (19300) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 10), .pdd (12600) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 6), .pdd (854000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 7), .pdd (289000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 8), .pdd (135000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((11, 5), .pdd (19400000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((11, 6), .pdd (3660000) { m := 1238, r := 0, t := 1 } 619 0 0 1)
      ]
    },
    {
      lamPrev := 2946500000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 11 / 1000, 2 / 125, 13 / 500, 39 / 1000, 49 / 1000, 123 / 2000, 33 / 500, 157 / 2000, 2 / 25, 51 / 500, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [639 / 10000000, 4113 / 10000000, 1097 / 2000000, 12617 / 10000000, 16823 / 10000000, 22431 / 10000000, 29909 / 10000000, 39879 / 10000000, 13293 / 2500000, 70897 / 10000000, 20383 / 2000000, 135887 / 10000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 32239 / 50,
        cert := { m := 1289, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 10), .pdd (1740) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 11), .pdd (1220) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((5, 9), .pdd (5180) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 10), .pdd (3300) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 11), .pdd (2310) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((7, 7), .pdd (84100) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 8), .pdd (37900) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 9), .pdd (21100) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 10), .pdd (13400) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 6), .pdd (671000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 7), .pdd (216000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 8), .pdd (97300) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 9), .pdd (54100) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((10, 5), .pdd (19300000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((10, 6), .pdd (3390000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((10, 7), .pdd (1090000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((11, 5), .pdd (22900000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((11, 6), .pdd (4020000) { m := 1238, r := 0, t := 1 } 619 0 0 1)
      ]
    },
    {
      lamPrev := 1337400000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 39 / 2000, 61 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 151 / 2000, 157 / 2000, 183 / 2000, 51 / 500, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [809 / 10000000, 4029 / 10000000, 2431 / 2500000, 6483 / 5000000, 17289 / 10000000, 5763 / 2500000, 30737 / 10000000, 40983 / 10000000, 13661 / 2500000, 72859 / 10000000, 48573 / 5000000, 16191 / 1250000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 63727 / 100,
        cert := { m := 1274, r := 27 / 50, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 10), .pdd (1760) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 11), .pdd (1200) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((8, 6), .pdd (681000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 7), .pdd (207000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 8), .pdd (89600) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 9), .pdd (48200) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((10, 5), .pdd (19300000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((10, 6), .pdd (3130000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((10, 7), .pdd (953000) { m := 1238, r := 0, t := 1 } 619 0 0 1)
      ]
    },
    {
      lamPrev := 552980000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 27 / 2000, 39 / 2000, 31 / 1000, 43 / 1000, 109 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500, 51 / 500, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [809 / 10000000, 617 / 1000000, 8227 / 10000000, 3237 / 2500000, 3453 / 2000000, 23021 / 10000000, 6139 / 2000000, 40927 / 10000000, 5457 / 1000000, 72761 / 10000000, 19403 / 2000000, 64677 / 5000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 31759 / 50,
        cert := { m := 1270, r := 9 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1230, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 10), .pdd (2230) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 11), .pdd (1500) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((5, 8), .pdd (14600) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 9), .pdd (7590) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 10), .pdd (4580) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 11), .pdd (3060) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((6, 7), .pdd (72400) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 8), .pdd (29900) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 9), .pdd (15500) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 10), .pdd (9340) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 11), .pdd (6250) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 6), .pdd (946000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 7), .pdd (270000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 8), .pdd (112000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((8, 9), .pdd (57800) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((10, 5), .pdd (22300000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((10, 6), .pdd (3320000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((10, 7), .pdd (948000) { m := 1238, r := 0, t := 1 } 619 0 0 1)
      ]
    },
    {
      lamPrev := 432060000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 29 / 2000, 39 / 2000, 31 / 1000, 91 / 2000, 23 / 400, 123 / 2000, 157 / 2000, 163 / 2000, 51 / 500, 51 / 500, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [999 / 10000000, 6089 / 10000000, 8119 / 10000000, 3237 / 2500000, 3453 / 2000000, 23021 / 10000000, 6139 / 2000000, 40927 / 10000000, 5457 / 1000000, 72761 / 10000000, 19403 / 2000000, 64677 / 5000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 63361 / 100,
        cert := { m := 1267, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1230, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1230, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1230, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1230, r := 0, t := 1 }),
        ((5, 8), .pdd (14550) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 9), .pdd (7460) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 10), .pdd (4460) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 11), .pdd (2970) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((6, 7), .pdd (71800) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 8), .pdd (29300) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 9), .pdd (15000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 10), .pdd (8980) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 11), .pdd (5970) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 5), .pdd (19200000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 6), .pdd (2790000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 7), .pdd (782000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 8), .pdd (319000) { m := 1238, r := 0, t := 1 } 619 0 0 1)
      ]
    },
    {
      lamPrev := 359260000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 3 / 200, 39 / 2000, 31 / 1000, 189 / 4000, 23 / 400, 8 / 125, 157 / 2000, 21 / 250, 51 / 500, 51 / 500, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [1209 / 10000000, 5999 / 10000000, 7999 / 10000000, 3237 / 2500000, 3453 / 2000000, 23021 / 10000000, 6139 / 2000000, 40927 / 10000000, 5457 / 1000000, 72761 / 10000000, 19403 / 2000000, 64677 / 5000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 15806 / 25,
        cert := { m := 1264, r := 12 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1230, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1230, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1230, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1230, r := 0, t := 1 }),
        ((5, 8), .pdd (14600) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 9), .pdd (7430) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 10), .pdd (4410) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 11), .pdd (2920) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((7, 6), .pdd (673000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 7), .pdd (187000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 8), .pdd (75200) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 9), .pdd (38300) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 10), .pdd (22800) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 5), .pdd (19500000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 6), .pdd (2780000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 7), .pdd (769000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 8), .pdd (310000) { m := 1238, r := 0, t := 1 } 619 0 0 1)
      ]
    },
    {
      lamPrev := 305830000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 3 / 200, 39 / 2000, 63 / 2000, 189 / 4000, 23 / 400, 33 / 500, 157 / 2000, 87 / 1000, 51 / 500, 51 / 500, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [1439 / 10000000, 59 / 100000, 7867 / 10000000, 3237 / 2500000, 3453 / 2000000, 23021 / 10000000, 6139 / 2000000, 40927 / 10000000, 5457 / 1000000, 72761 / 10000000, 19403 / 2000000, 64677 / 5000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 15776 / 25,
        cert := { m := 1262, r := 2 / 25, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 1230, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 9), .pdd (4410) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 10), .pdd (2610) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 11), .pdd (1720) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((7, 6), .pdd (676000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 7), .pdd (185000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 8), .pdd (74100) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 9), .pdd (37500) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 10), .pdd (22200) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 5), .pdd (19200000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 6), .pdd (2690000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 7), .pdd (737000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 8), .pdd (295000) { m := 1238, r := 0, t := 1 } 619 0 0 1)
      ]
    },
    {
      lamPrev := 265650000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 3 / 200, 1 / 50, 13 / 400, 189 / 4000, 23 / 400, 17 / 250, 157 / 2000, 89 / 1000, 51 / 500, 51 / 500, 14 / 125, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [1689 / 10000000, 1533 / 2500000, 511 / 625000, 6571 / 5000000, 17523 / 10000000, 5841 / 2500000, 31153 / 10000000, 20769 / 5000000, 11077 / 2000000, 73847 / 10000000, 98463 / 10000000, 26257 / 2000000, 166387 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 62809 / 100,
        cert := { m := 1256, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1230, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 11), .pdd (831) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((3, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 9), .pdd (4420) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 10), .pdd (2600) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 11), .pdd (1710) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((7, 6), .pdd (674000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 7), .pdd (183000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 8), .pdd (72600) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 9), .pdd (36500) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 10), .pdd (21500) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 5), .pdd (19400000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 6), .pdd (2690000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 7), .pdd (729000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 8), .pdd (289000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((12, 4), .pdd (5150000000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((12, 5), .pdd (183000000) { m := 1238, r := 0, t := 1 } 619 0 0 1)
      ]
    },
    {
      lamPrev := 187740000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 11 / 500, 71 / 2000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 51 / 500, 119 / 1000, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [2249 / 10000000, 6749 / 10000000, 5179 / 5000000, 1839 / 1250000, 19617 / 10000000, 6539 / 2500000, 279 / 80000, 93 / 20000, 62001 / 10000000, 20667 / 2500000, 4409 / 400000, 18783 / 1250000, 268101 / 10000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 12317 / 20,
        cert := { m := 1231, r := 7 / 10, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1230, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 11), .pdd (826) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((3, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 9), .pdd (4380) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 10), .pdd (2550) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 11), .pdd (1660) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((4, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((7, 6), .pdd (786000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 7), .pdd (208000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 8), .pdd (81100) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 9), .pdd (40200) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((7, 10), .pdd (23400) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 5), .pdd (19900000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 6), .pdd (2670000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 7), .pdd (705000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 8), .pdd (275000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((12, 4), .pdd (5170000000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((12, 5), .pdd (174000000) { m := 1238, r := 0, t := 1 } 619 0 0 1)
      ]
    },
    {
      lamPrev := 44456000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 1 / 40, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 51 / 500, 249 / 2000, 137 / 1000, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [2249 / 10000000, 6749 / 10000000, 3033 / 2500000, 16177 / 10000000, 2157 / 1000000, 28761 / 10000000, 9587 / 2500000, 51131 / 10000000, 2727 / 400000, 90901 / 10000000, 60601 / 5000000, 161603 / 10000000, 215471 / 10000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 60929 / 100,
        cert := { m := 1218, r := 29 / 50, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (1216) { m := 1231, r := 7 / 10, t := 6 } 616 4 375 10000),
        ((3, 11), .pdd (785) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((3, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 9), .pdd (4470) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((4, 10), .pdd (2580) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((4, 11), .pdd (1670) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((4, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((8, 5), .pdd (12700000) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((8, 6), .pdd (1680000) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((8, 7), .pdd (442000) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((8, 8), .pdd (171000) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((8, 9), .pdd (84100) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((11, 4), .pdd (1820000000) { m := 1231, r := 7 / 10, t := 2 } 616 1 15 100),
        ((11, 5), .pdd (62000000) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((11, 6), .pdd (8250000) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((12, 4), .pdd (3200000000) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((12, 5), .pdd (109000000) { m := 1231, r := 0, t := 1 } 616 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_m1_r0_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid1_seventeen_W_P (some B_mid0_seventeen_W_P) caps_17_w17_2 chain_17_P_m1_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_seventeen_W_P_m1
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_seventeen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_seventeen_W_P primes_seventeen_W_P
    537 0 0 1 modulus_seventeen_W_P primes_seventeen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_P.toFinset, q) = NQ_seventeen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_P_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 17) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_seventeen_W_P) (Q := primes_seventeen_W_P.toFinset) (facs := facsBase17)
    (tab := GcdShiftGen.dmaxTable 17) (Mn := StagedCells.sharpM_17)
    (B_mid := B_mid1_seventeen_W_P) (H0 := 1522) (B_prior := (some B_mid0_seventeen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_17_ok hdvd GcdShiftGen.checkDmaxTable_17_ok sharpM_17_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_seventeen_W_P_m0 hprev hprime_divs v hv hprim) (by norm_num)
    caps_17_w17_2 chain_17_P_m1_r0
    rfl (by norm_num [chain_17_P_m1_r0]) rfl (by norm_num [chain_17_P_m1_r0])
    (fun k₀ hmax => h0_shape_seventeen_1522 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_17_P_m1_r0, caps_17_w17_2] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w17_2_ok j hj1 hjle R hR0
        (by simpa [caps_17_w17_2] using hRle) (by simpa [caps_17_w17_2] using hcap_ne) s hs)
    chain_17_P_m1_r0_ok

def B_mid2_seventeen_W_P : ℚ := 578

def chain_17_P_m2_i0_r4 : WIntervalChainRat := {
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
        Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 50, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000, 157 / 2000, 11 / 126, 1 / 9],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 26403 / 25000000, 8801 / 6250000, 37551 / 20000000, 250341 / 100000000, 333789 / 100000000, 111263 / 25000000, 329051 / 50000000, 87747 / 10000000, 377891 / 20000000],
        B' := 2613 / 4,
        cert := { m := 1306, r := 1 / 2, t := 4 }
      },
      closures := [
        ((4, 11), .pdd (551) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .pdd (465) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 10), .pdd (1380) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (1080) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 9), .pdd (4330) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (3190) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (2520) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (13300) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (8860) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (6530) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 7), .pdd (41500) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 8), .pdd (23800) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 9), .pdd (15900) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (133000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (75900) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((10, 6), .pdd (414000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((10, 7), .pdd (184000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 1157200000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 3 / 200, 49 / 2000, 7 / 200, 19 / 400, 11 / 200, 123 / 2000, 157 / 2000, 157 / 2000, 23 / 250, 1 / 9],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 920607 / 100000000, 388129 / 25000000],
        B' := 63833 / 100,
        cert := { m := 1276, r := 33 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 13), .pdd (211) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 11), .pdd (671) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .pdd (543) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 9), .pdd (2710) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (1890) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (1420) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 8), .pdd (8300) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (5150) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (3580) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (2690) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (37100) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (19300) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (12000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (8340) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 6), .pdd (334000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (131000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (68100) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((11, 5), .pdd (7080000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((11, 6), .pdd (1650000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 199950000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 7 / 400, 61 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 151 / 2000, 157 / 2000, 183 / 2000, 51 / 500, 1 / 9],
        ds := [4271 / 100000000, 9113 / 50000000, 9777 / 10000000, 3259 / 2500000, 86907 / 50000000, 231753 / 100000000, 61801 / 20000000, 412007 / 100000000, 549343 / 100000000, 366229 / 50000000, 976611 / 100000000, 325537 / 25000000],
        B' := 63219 / 100,
        cert := { m := 1264, r := 19 / 50, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (317) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 10), .pdd (1110) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 11), .pdd (794) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .pdd (618) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 9), .pdd (4010) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (2630) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (1890) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 8), .pdd (14900) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (8620) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (5660) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (4050) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (59600) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (28300) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (16300) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (10700) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 6), .pdd (303000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 7), .pdd (105000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 8), .pdd (49800) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 9), .pdd (28700) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((10, 5), .pdd (7130000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((10, 6), .pdd (1400000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((10, 7), .pdd (482000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((11, 5), .pdd (13500000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((11, 6), .pdd (2650000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 97177000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 17 / 2000, 39 / 2000, 31 / 1000, 41 / 1000, 21 / 400, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500, 51 / 500, 1 / 9],
        ds := [4271 / 100000000, 197 / 800000, 97643 / 100000000, 130191 / 100000000, 173589 / 100000000, 57863 / 25000000, 308603 / 100000000, 411471 / 100000000, 137157 / 25000000, 45719 / 6250000, 975339 / 100000000, 1300453 / 100000000],
        B' := 2519 / 4,
        cert := { m := 1259, r := 1 / 2, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 12), .pdd (338) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 10), .pdd (1340) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 11), .pdd (943) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .pdd (722) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (8330) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 9), .pdd (4660) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (2990) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (2100) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 7), .pdd (37000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 8), .pdd (16900) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (9470) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (6060) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (4260) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 6), .pdd (389000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 7), .pdd (128000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 8), .pdd (58300) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 9), .pdd (32700) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((10, 5), .pdd (7490000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((10, 6), .pdd (1360000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((10, 7), .pdd (448000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 72867000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 39 / 2000, 31 / 1000, 11 / 250, 111 / 2000, 123 / 2000, 157 / 2000, 159 / 2000, 51 / 500, 51 / 500, 1 / 9],
        ds := [4271 / 100000000, 1989 / 6250000, 39 / 40000, 13 / 10000, 86667 / 50000000, 28889 / 12500000, 6163 / 2000000, 410867 / 100000000, 547823 / 100000000, 730431 / 100000000, 973909 / 100000000, 649273 / 50000000],
        B' := 62769 / 100,
        cert := { m := 1255, r := 19 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (8193) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 9), .pdd (4530) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (2880) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (2010) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 7), .pdd (37200) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 8), .pdd (16700) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (9270) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (5880) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (4100) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 5), .pdd (7140000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 6), .pdd (1260000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (407000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (183000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 57217000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 100, 39 / 2000, 31 / 1000, 23 / 500, 23 / 400, 63 / 1000, 157 / 2000, 167 / 2000, 51 / 500, 51 / 500, 1 / 9],
        ds := [4271 / 100000000, 8931 / 25000000, 48711 / 50000000, 129897 / 100000000, 43299 / 25000000, 14433 / 6250000, 61581 / 20000000, 20527 / 5000000, 547387 / 100000000, 14597 / 2000000, 486567 / 50000000, 162189 / 12500000],
        B' := 31339 / 50,
        cert := { m := 1253, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (8290) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 9), .pdd (4540) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (2860) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (1980) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 7), .pdd (38300) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 8), .pdd (17000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (9320) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (5860) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (4060) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 6), .pdd (302000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (95500) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (42400) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (23300) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (14600) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 5), .pdd (7060000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 6), .pdd (1220000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (386000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (172000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 51378000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 21 / 2000, 39 / 2000, 31 / 1000, 189 / 4000, 23 / 400, 8 / 125, 157 / 2000, 17 / 200, 51 / 500, 51 / 500, 1 / 9],
        ds := [4271 / 100000000, 2489 / 6250000, 97341 / 100000000, 32447 / 25000000, 173051 / 100000000, 46147 / 20000000, 307647 / 100000000, 102549 / 25000000, 546929 / 100000000, 729239 / 100000000, 972319 / 100000000, 648213 / 50000000],
        B' := 15648 / 25,
        cert := { m := 1251, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (8240) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 9), .pdd (4490) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (2820) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (1950) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((7, 6), .pdd (307000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (96200) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (42500) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (23200) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (14500) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 5), .pdd (7120000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 6), .pdd (1220000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (382000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (169000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 46476000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 39 / 2000, 31 / 1000, 189 / 4000, 23 / 400, 131 / 2000, 157 / 2000, 173 / 2000, 51 / 500, 51 / 500, 1 / 9],
        ds := [4271 / 100000000, 44123 / 100000000, 19451 / 20000000, 64837 / 50000000, 172899 / 100000000, 57633 / 25000000, 307377 / 100000000, 102459 / 25000000, 34153 / 6250000, 364299 / 50000000, 194293 / 20000000, 1295287 / 100000000],
        B' := 62513 / 100,
        cert := { m := 1250, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((7, 6), .pdd (305000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (94900) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (41700) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (22600) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (14100) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 5), .pdd (7150000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 6), .pdd (1210000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (378000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (166000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 42319000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 39 / 2000, 63 / 2000, 189 / 4000, 23 / 400, 67 / 1000, 157 / 2000, 11 / 125, 51 / 500, 51 / 500, 223 / 2000],
        ds := [4271 / 100000000, 44123 / 100000000, 12243 / 12500000, 4081 / 3125000, 174123 / 100000000, 58041 / 25000000, 309553 / 100000000, 206369 / 50000000, 275159 / 50000000, 366879 / 50000000, 195669 / 20000000, 65223 / 5000000],
        B' := 62453 / 100,
        cert := { m := 1249, r := 3 / 50, t := 2 }
      },
      closures := [
        ((4, 9), .pdd (2700) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 10), .pdd (1680) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 11), .pdd (1150) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((7, 6), .pdd (302000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (93400) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (40800) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (22100) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (13800) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 5), .pdd (7160000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 6), .pdd (1200000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (372000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (163000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((12, 4), .pdd (1370000000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((12, 5), .pdd (66200000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 39435000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 39 / 2000, 4 / 125, 189 / 4000, 23 / 400, 17 / 250, 157 / 2000, 179 / 2000, 51 / 500, 51 / 500, 113 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 100623 / 100000000, 33541 / 25000000, 89443 / 50000000, 47703 / 20000000, 318021 / 100000000, 106007 / 25000000, 565371 / 100000000, 188457 / 25000000, 201021 / 20000000, 1340141 / 100000000],
        B' := 62223 / 100,
        cert := { m := 1244, r := 23 / 50, t := 4 }
      },
      closures := [
        ((4, 9), .pdd (2700) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 10), .pdd (1680) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 11), .pdd (1150) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((7, 6), .pdd (301400) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (92800) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (40400) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (21800) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (13600) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 5), .pdd (7080000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 6), .pdd (1180000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (364000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (158000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((12, 4), .pdd (1360000000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((12, 5), .pdd (65300000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 30109000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 21 / 1000, 69 / 2000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 51 / 500, 237 / 2000],
        ds := [4271 / 100000000, 44123 / 100000000, 110753 / 100000000, 147671 / 100000000, 39379 / 20000000, 262527 / 100000000, 87509 / 25000000, 93343 / 20000000, 622287 / 100000000, 207429 / 25000000, 69143 / 6250000, 1475051 / 100000000],
        B' := 15352 / 25,
        cert := { m := 1228, r := 4 / 25, t := 4 }
      },
      closures := [
        ((3, 11), .pdd (561) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((3, 12), .pdd (418) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 9), .pdd (2657) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 10), .pdd (1640) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 11), .pdd (1110) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .pdd (831) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((7, 6), .pdd (338000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (102000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (43900) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (23400) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (14400) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 5), .pdd (7060000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 6), .pdd (1150000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (347000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (149000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((12, 4), .pdd (1360000000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((12, 5), .pdd (62800000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 11538000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 51 / 500, 111 / 1000, 137 / 1000],
        ds := [809 / 10000000, 4029 / 10000000, 13203 / 10000000, 4401 / 2500000, 1467 / 625000, 31297 / 10000000, 4173 / 1000000, 1391 / 250000, 74187 / 10000000, 98917 / 10000000, 13189 / 1000000, 128947 / 5000000],
        B' := 59123 / 100,
        cert := { m := 1182, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 11), .pdd (565) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((3, 12), .pdd (416) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 9), .pdd (2910) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((4, 10), .pdd (1760) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((4, 11), .pdd (1180) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((8, 5), .pdd (5660000) { m := 1228, r := 0, t := 1 } 615 16 57 1000),
        ((8, 6), .pdd (869000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 7), .pdd (252000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 8), .pdd (105000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 9), .pdd (54700) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((11, 4), .pdd (1010000000) { m := 1228, r := 0, t := 1 } 615 16 57 1000),
        ((11, 5), .pdd (43100000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((11, 6), .pdd (6620000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((12, 4), .pdd (1140000000) { m := 1228, r := 0, t := 1 } 615 1 9 10),
        ((12, 5), .pdd (48800000) { m := 1228, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 784430000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000, 293 / 2000],
        ds := [2249 / 10000000, 3047 / 2500000, 16787 / 10000000, 22383 / 10000000, 7461 / 2500000, 2487 / 625000, 829 / 156250, 35371 / 5000000, 94323 / 10000000, 31441 / 2500000, 83843 / 5000000, 111791 / 5000000],
        B' := 55597 / 100,
        cert := { m := 1111, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 12), .pdd (181 / 5) { m := 1182, r := 0, t := 1 } 592 2 38 100),
        ((2, 13), .pdd (327 / 10) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 10), .pdd (140) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((3, 11), .pdd (110) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((3, 12), .pdd (464 / 5) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((10, 4), .pdd (2800000) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((10, 5), .pdd (412000) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((10, 6), .pdd (133000) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((10, 7), .pdd (63400) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((11, 4), .pdd (4290000) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((11, 5), .pdd (631000) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((11, 6), .pdd (204000) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((12, 3), .pdd (245000000) { m := 1182, r := 2 / 5, t := 2 } 592 16 48 1000),
        ((12, 4), .pdd (6100000) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((12, 5), .pdd (898000) { m := 1182, r := 0, t := 1 } 592 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_m2_i0_r4_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid2_seventeen_W_P (some B_mid1_seventeen_W_P) caps_17_w17_2 chain_17_P_m2_i0_r4 = true := by
  decide +kernel

def chain_17_P_m2_i0_r5 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 400, 7 / 500, 3 / 125, 31 / 1000, 79 / 2000, 49 / 1000, 123 / 2000, 17 / 250, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 9113 / 50000000, 27947 / 50000000, 55067 / 50000000, 73423 / 50000000, 39159 / 20000000, 13053 / 5000000, 348081 / 100000000, 464109 / 100000000, 618813 / 100000000, 206271 / 25000000],
        B' := 63761 / 100,
        cert := { m := 1275, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 13), .pdd (194) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 11), .pdd (550) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .pdd (472) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 10), .pdd (1690) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (1390) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 8), .pdd (8193) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (5310) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (3830) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (3160) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (17200) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (11200) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (8040) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 7), .pdd (55800) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 8), .pdd (30800) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 9), .pdd (20000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 6), .pdd (308000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (130000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (71700) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((10, 6), .pdd (586000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((10, 7), .pdd (247000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 144780000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 19 / 1000, 59 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 37 / 500, 157 / 2000, 179 / 2000, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 13999 / 12500000, 149323 / 100000000, 99549 / 50000000, 33183 / 12500000, 11061 / 3125000, 3687 / 781250, 629249 / 100000000, 838999 / 100000000, 559333 / 50000000],
        B' := 611,
        cert := { m := 1222, r := 0, t := 1 }
      },
      closures := [
        ((3, 12), .pdd (312) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 10), .pdd (1120) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 11), .pdd (858) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .pdd (694) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 9), .pdd (3860) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (2540) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (1950) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 8), .pdd (14300) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (8300) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (5470) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (4180) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (56700) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (27100) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (15700) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (10300) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 6), .pdd (303000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 7), .pdd (106000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 8), .pdd (50400) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 9), .pdd (29200) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 6), .pdd (753000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (262000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (125000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((10, 5), .pdd (7180000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((10, 6), .pdd (1420000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((10, 7), .pdd (496000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((11, 5), .pdd (12600000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((11, 6), .pdd (2500000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 6327700000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 3 / 250, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 51 / 500, 47 / 400],
        ds := [809 / 10000000, 4949 / 10000000, 2957 / 2000000, 9857 / 5000000, 13143 / 5000000, 4381 / 1250000, 46731 / 10000000, 62309 / 10000000, 83079 / 10000000, 110773 / 10000000, 73849 / 5000000],
        B' := 28791 / 50,
        cert := { m := 1151, r := 16 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 13), .pdd (138) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 11), .pdd (467) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((3, 12), .pdd (364) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 9), .pdd (2120) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((4, 10), .pdd (1320) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((4, 11), .pdd (971) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (8820) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((5, 9), .pdd (4800) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((5, 10), .pdd (3000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((5, 11), .pdd (2200) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 7), .pdd (43000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((6, 8), .pdd (19000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((6, 9), .pdd (10300) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((6, 10), .pdd (6460) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((6, 11), .pdd (4730) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((7, 6), .pdd (278000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((7, 7), .pdd (87400) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((7, 8), .pdd (38500) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((7, 9), .pdd (21000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((7, 10), .pdd (13100) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((8, 5), .pdd (3040000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((8, 6), .pdd (527000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((8, 7), .pdd (166000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((8, 8), .pdd (73200) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((8, 9), .pdd (39800) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((9, 5), .pdd (5430000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((9, 6), .pdd (941000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((9, 7), .pdd (296000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((9, 8), .pdd (131000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((10, 5), .pdd (11600000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((10, 6), .pdd (2000000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((10, 7), .pdd (630000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((11, 4), .pdd (358000000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((11, 5), .pdd (18600000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((11, 6), .pdd (3230000) { m := 1222, r := 0, t := 1 } 611 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_m2_i0_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid2_seventeen_W_P (some B_mid1_seventeen_W_P) caps_17_w17_2 chain_17_P_m2_i0_r5 = true := by
  decide +kernel

def chain_17_P_m2_i0_r6 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 400, 3 / 200, 49 / 2000, 77 / 2000, 49 / 1000, 23 / 400, 123 / 2000, 157 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 67493 / 100000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000],
        B' := 2457 / 4,
        cert := { m := 1228, r := 1 / 2, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 11), .pdd (856) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .pdd (707) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 9), .pdd (2660) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (1950) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (1530) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 8), .pdd (8590) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (5600) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (4090) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (3220) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (37300) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (19200) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (12500) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (9130) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 7), .pdd (98900) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 8), .pdd (50800) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 9), .pdd (33100) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 6), .pdd (381000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (146000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (75200) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((10, 6), .pdd (1140000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((10, 7), .pdd (438000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 7276000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500],
        ds := [809 / 10000000, 4029 / 10000000, 61 / 40000, 10167 / 5000000, 3389 / 1250000, 723 / 200000, 48201 / 10000000, 64269 / 10000000, 85693 / 10000000, 57129 / 5000000],
        B' := 14118 / 25,
        cert := { m := 1129, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 11), .pdd (609) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((3, 12), .pdd (463) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 9), .pdd (2740) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((4, 10), .pdd (1780) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((4, 11), .pdd (1270) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (11100) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((5, 9), .pdd (6220) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (4030) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (2870) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 7), .pdd (56200) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((6, 8), .pdd (23800) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (13400) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (8670) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (6170) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((7, 6), .pdd (384000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (114000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (48400) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (27200) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (17600) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 6), .pdd (790000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 7), .pdd (235000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 8), .pdd (99600) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 9), .pdd (55800) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((9, 5), .pdd (8190000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((9, 6), .pdd (1300000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (387000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (164000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((10, 5), .pdd (17400000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((10, 6), .pdd (2770000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((10, 7), .pdd (824000) { m := 1228, r := 0, t := 1 } 615 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_m2_i0_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid2_seventeen_W_P (some B_mid1_seventeen_W_P) caps_17_w17_2 chain_17_P_m2_i0_r6 = true := by
  decide +kernel

def chain_17_P_m2_i0_r7 : WIntervalChainRat := {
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
        Rs := [1 / 306, 11 / 1000, 39 / 2000, 31 / 1000, 41 / 1000, 1 / 20, 123 / 2000, 157 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 44123 / 100000000, 103689 / 100000000, 166899 / 100000000, 222533 / 100000000, 296711 / 100000000, 79123 / 20000000, 527487 / 100000000, 703317 / 100000000],
        B' := 14246 / 25,
        cert := { m := 1139, r := 17 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 12), .pdd (413) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 10), .pdd (1520) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 11), .pdd (1120) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (8260) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 9), .pdd (4970) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (3380) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (2500) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 7), .pdd (37200) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 8), .pdd (18600) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (11200) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (7600) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (5620) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (73400) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (36700) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (22100) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (15000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 6), .pdd (321000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 7), .pdd (116000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 8), .pdd (57900) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((8, 9), .pdd (34800) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 6), .pdd (942000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (340000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (170000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_m2_i0_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid2_seventeen_W_P (some B_mid1_seventeen_W_P) caps_17_w17_2 chain_17_P_m2_i0_r7 = true := by
  decide +kernel

def chain_17_P_m2_i0_r8 : WIntervalChainRat := {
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
        Rs := [9 / 2000, 3 / 250, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000],
        ds := [809 / 10000000, 4949 / 10000000, 1737 / 1000000, 23161 / 10000000, 15441 / 5000000, 41177 / 10000000, 54903 / 10000000, 14641 / 2000000],
        B' := 1067 / 2,
        cert := { m := 1067, r := 0, t := 1 }
      },
      closures := [
        ((1, 16), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 13), .pdd (196) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 11), .pdd (713) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((3, 12), .pdd (535) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 9), .pdd (3330) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((4, 10), .pdd (2120) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((4, 11), .pdd (1480) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (13600) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((5, 9), .pdd (7550) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (4800) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (3360) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 7), .pdd (65400) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((6, 8), .pdd (29300) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (16200) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (10300) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (7220) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((7, 6), .pdd (415000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (133000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (59600) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (33000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (21000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((8, 6), .pdd (854000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((8, 7), .pdd (273000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((8, 8), .pdd (123000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((8, 9), .pdd (67800) { m := 1229, r := 0, t := 1 } 615 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_m2_i0_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid2_seventeen_W_P (some B_mid1_seventeen_W_P) caps_17_w17_2 chain_17_P_m2_i0_r8 = true := by
  decide +kernel

def chain_17_P_m2_i0_r9 : WIntervalChainRat := {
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
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 2403 / 1000000, 801 / 250000, 267 / 62500, 89 / 15625],
        B' := 12508 / 25,
        cert := { m := 1000, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 12), .pdd (477 / 10) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((2, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 10), .pdd (173) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((3, 11), .pdd (142) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((3, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 9), .pdd (535) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((4, 10), .pdd (417) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((4, 11), .pdd (344) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (1690) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 9), .pdd (1210) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 10), .pdd (946) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 11), .pdd (780) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 7), .pdd (5690) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 8), .pdd (3630) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 9), .pdd (2610) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 10), .pdd (2030) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 11), .pdd (1680) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((7, 6), .pdd (22200) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((7, 7), .pdd (11600) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((7, 8), .pdd (7370) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((7, 9), .pdd (5300) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((7, 10), .pdd (4130) { m := 1183, r := 0, t := 1 } 592 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_m2_i0_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid2_seventeen_W_P (some B_mid1_seventeen_W_P) caps_17_w17_2 chain_17_P_m2_i0_r9 = true := by
  decide +kernel

def chain_17_P_m2_i0_r10 : WIntervalChainRat := {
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
        ((1, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 12), .pdd (133 / 2) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((2, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 10), .pdd (262) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((3, 11), .pdd (207) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((3, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 9), .pdd (856) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((4, 10), .pdd (633) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((4, 11), .pdd (499) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (2870) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 9), .pdd (1940) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 10), .pdd (1440) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 11), .pdd (1130) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 7), .pdd (10500) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 8), .pdd (6170) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 9), .pdd (4170) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 10), .pdd (3090) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 11), .pdd (2430) { m := 1176, r := 0, t := 1 } 589 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_m2_i0_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid2_seventeen_W_P (some B_mid1_seventeen_W_P) caps_17_w17_2 chain_17_P_m2_i0_r10 = true := by
  decide +kernel

def chain_17_P_m2_i0_r11 : WIntervalChainRat := {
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
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 33049 / 10000000],
        B' := 26269 / 50,
        cert := { m := 1050, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 12), .pdd (144) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((2, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 10), .pdd (678) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((3, 11), .pdd (485) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((3, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 9), .pdd (2500) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((4, 10), .pdd (1640) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((4, 11), .pdd (1170) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (9800) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((5, 9), .pdd (5670) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((5, 10), .pdd (3710) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((5, 11), .pdd (2660) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_m2_i0_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid2_seventeen_W_P (some B_mid1_seventeen_W_P) caps_17_w17_2 chain_17_P_m2_i0_r11 = true := by
  decide +kernel

private def Wlo_17_P_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_17_P_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 17 / 2

private def capsOf_17_P_m2 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_17_w17_2

private def chainOf_17_P_m2 (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_17_P_m2_i0_r4
  | _, 1 => chain_17_P_m2_i0_r5
  | _, 2 => chain_17_P_m2_i0_r6
  | _, 3 => chain_17_P_m2_i0_r7
  | _, 4 => chain_17_P_m2_i0_r8
  | _, 5 => chain_17_P_m2_i0_r9
  | _, 6 => chain_17_P_m2_i0_r10
  | _, _ => chain_17_P_m2_i0_r11

private def ivList_17_P_m2 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_seventeen_W_P_m2
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_seventeen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_seventeen_W_P primes_seventeen_W_P
    537 0 0 1 modulus_seventeen_W_P primes_seventeen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_P.toFinset, q) = NQ_seventeen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_P_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 17) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_seventeen_W_P) (Q := primes_seventeen_W_P.toFinset) (facs := facsBase17)
    (tab := GcdShiftGen.dmaxTable 17) (Mn := StagedCells.sharpM_17)
    (B_mid := B_mid2_seventeen_W_P) (B_prior := (some B_mid1_seventeen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_17_ok hdvd GcdShiftGen.checkDmaxTable_17_ok sharpM_17_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_seventeen_W_P_m1 hprev hprime_divs v hv hprim)
    ivList_17_P_m2 Wlo_17_P_m2 Whi_17_P_m2 capsOf_17_P_m2 (fun _ => Fin 8) chainOf_17_P_m2
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_17_P_m2], by norm_num [Wlo_17_P_m2]; linarith, by norm_num [Whi_17_P_m2]; linarith⟩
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
    · have hrcap : scCap17 r a ≤ (chainOf_17_P_m2 iv ⟨r - 4, by omega⟩).Dcell := by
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
      have hr_eq : (chainOf_17_P_m2 iv ⟨r - 4, by omega⟩).r = r := by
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
    · have hr_eq : (chainOf_17_P_m2 iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_17_P_m2 iv ⟨7, by omega⟩).Dcell = 34271896307633 := by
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
      · rw [show chainOf_17_P_m2 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_17_P_m2_i0_r4 from rfl]; dsimp only [chain_17_P_m2_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (4863 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P_m2 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_17_P_m2_i0_r5 from rfl]; dsimp only [chain_17_P_m2_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1916 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P_m2 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_17_P_m2_i0_r6 from rfl]; dsimp only [chain_17_P_m2_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P_m2 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_17_P_m2_i0_r7 from rfl]; dsimp only [chain_17_P_m2_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P_m2 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_17_P_m2_i0_r8 from rfl]; dsimp only [chain_17_P_m2_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P_m2 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_17_P_m2_i0_r9 from rfl]; dsimp only [chain_17_P_m2_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P_m2 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_17_P_m2_i0_r10 from rfl]; dsimp only [chain_17_P_m2_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (347 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P_m2 ⟨0, hiv⟩ ⟨7, hck⟩ = chain_17_P_m2_i0_r11 from rfl]; dsimp only [chain_17_P_m2_i0_r11]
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
        (by simpa [capsOf_17_P_m2, caps_17_w17_2] using hRle) (by simpa [capsOf_17_P_m2, caps_17_w17_2] using hcap_ne) s hs
      simpa [Whi_17_P_m2] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_17_P_m2_i0_r4_ok
      · exact chain_17_P_m2_i0_r5_ok
      · exact chain_17_P_m2_i0_r6_ok
      · exact chain_17_P_m2_i0_r7_ok
      · exact chain_17_P_m2_i0_r8_ok
      · exact chain_17_P_m2_i0_r9_ok
      · exact chain_17_P_m2_i0_r10_ok
      · exact chain_17_P_m2_i0_r11_ok

def B_mid3_seventeen_W_P : ℚ := 553

def chain_17_P_m3_i0_r4 : WIntervalChainRat := {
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
        Rs := [1 / 306, 1 / 144, 3 / 250, 43 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 7 / 100, 157 / 2000, 11 / 126, 1 / 9],
        ds := [4271 / 100000000, 1877 / 12500000, 19153 / 50000000, 22181 / 20000000, 73937 / 50000000, 98583 / 50000000, 32861 / 12500000, 175259 / 50000000, 233679 / 50000000, 124629 / 20000000, 830861 / 100000000, 377891 / 20000000],
        B' := 64963 / 100,
        cert := { m := 1299, r := 13 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (221 / 25) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .pdd (103 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (139 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (16) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .pdd (189 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (26) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (151 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .pdd (349 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (509 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (121 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (701 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 8), .pdd (847 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 9), .pdd (104) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 10), .pdd (124) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 7), .pdd (119) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 8), .pdd (152) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 9), .pdd (186) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 6), .pdd (187) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 7), .pdd (252) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 8), .pdd (322) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 6), .pdd (390) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 7), .pdd (525) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    },
    {
      lamPrev := 755980000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 51 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 139 / 2000, 157 / 2000, 11 / 125, 51 / 500, 1 / 9],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 6559 / 5000000, 174907 / 100000000, 23321 / 10000000, 310947 / 100000000, 103649 / 25000000, 110559 / 20000000, 737061 / 100000000, 982749 / 100000000, 327583 / 25000000],
        B' := 15903 / 25,
        cert := { m := 1272, r := 6 / 25, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (58 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 10), .pdd (1813 / 100) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (99 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (109 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((5, 9), .pdd (303 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (67 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (183 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .pdd (403 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (291 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (326 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (721 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (787 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 7), .pdd (483 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 8), .pdd (110) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 9), .pdd (123) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 10), .pdd (136) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 6), .pdd (186) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 7), .pdd (214) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 8), .pdd (244) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 9), .pdd (274) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 6), .pdd (388) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 7), .pdd (447) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 8), .pdd (509) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 5), .pdd (680) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 6), .pdd (779) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 7), .pdd (897) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 5), .pdd (1130) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 6), .pdd (1290) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    },
    {
      lamPrev := 154170000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 17 / 400, 111 / 2000, 123 / 2000, 157 / 2000, 17 / 200, 51 / 500, 51 / 500, 229 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 103853 / 100000000, 138471 / 100000000, 184629 / 100000000, 61543 / 25000000, 32823 / 10000000, 10941 / 2500000, 3647 / 625000, 778027 / 100000000, 103737 / 10000000, 34579 / 2500000],
        B' := 31353 / 50,
        cert := { m := 1254, r := 3 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (379 / 50) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (23 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (63 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 10), .pdd (221 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (231 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (123 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((5, 8), .pdd (42) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (441 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (463 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (242 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .pdd (257 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 7), .pdd (773 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (809 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (849 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (89) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (931 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 6), .pdd (291) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 7), .pdd (300) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 8), .pdd (314) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 9), .pdd (329) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 5), .pdd (680) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 6), .pdd (665) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 7), .pdd (684) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 8), .pdd (716) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 5), .pdd (1040) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 6), .pdd (1020) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 7), .pdd (1050) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((12, 4), .pdd (6050) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((12, 5), .pdd (5040) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    },
    {
      lamPrev := 53142000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 9 / 1000, 41 / 2000, 17 / 500, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000, 51 / 500, 109 / 1000, 137 / 1000],
        ds := [4271 / 100000000, 9 / 32000, 12771 / 10000000, 4257 / 2500000, 1419 / 625000, 473 / 156250, 403627 / 100000000, 53817 / 10000000, 717561 / 100000000, 239187 / 25000000, 79729 / 6250000, 688731 / 25000000],
        B' := 6017 / 10,
        cert := { m := 1203, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (193 / 25) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 11), .pdd (137 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (71 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (153 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 9), .pdd (132 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (267 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (271 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (281 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((5, 8), .pdd (519 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (521 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (264 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (268 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .pdd (278 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 7), .pdd (113) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (112) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (112) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (113) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (115) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 6), .pdd (240) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 7), .pdd (229) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 8), .pdd (227) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 9), .pdd (228) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 10), .pdd (231) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 5), .pdd (925) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 6), .pdd (814) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 7), .pdd (777) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 8), .pdd (768) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 4), .pdd (5960) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 5), .pdd (4230) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 6), .pdd (3730) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((12, 4), .pdd (6290) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((12, 5), .pdd (4470) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    },
    {
      lamPrev := 2688900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 200, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000, 137 / 1000],
        ds := [4271 / 100000000, 85719 / 100000000, 147529 / 100000000, 98353 / 50000000, 10491 / 4000000, 349701 / 100000000, 466269 / 100000000, 621693 / 100000000, 33157 / 4000000, 552617 / 50000000, 736823 / 50000000, 982431 / 50000000],
        B' := 29203 / 50,
        cert := { m := 1168, r := 3 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (997 / 100) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 14), .pdd (51 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 10), .pdd (117 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 11), .pdd (22) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (213 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (108 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 9), .pdd (617 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (283 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (53) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (257 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((8, 5), .pdd (3060) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 6), .pdd (2000) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 7), .pdd (1550) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 8), .pdd (1310) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 9), .pdd (1160) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 4), .pdd (20000) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 5), .pdd (9140) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 6), .pdd (5980) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 7), .pdd (4620) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 4), .pdd (30700) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 5), .pdd (14000) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 6), .pdd (9160) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    },
    {
      lamPrev := 337650000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000, 589 / 4000],
        ds := [809 / 10000000, 6367 / 5000000, 16979 / 10000000, 22639 / 10000000, 15093 / 5000000, 40249 / 10000000, 26833 / 5000000, 14311 / 2000000, 95407 / 10000000, 12721 / 1000000, 84807 / 5000000, 226153 / 10000000],
        B' := 14083 / 25,
        cert := { m := 1126, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 12), .pdd (139 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 13), .pdd (68 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((12, 3), .pdd (1610000) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((12, 4), .pdd (200000) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((12, 5), .pdd (67000) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    },
    {
      lamPrev := 29416000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000, 589 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 8481 / 5000000, 2827 / 1250000, 6031 / 2000000, 40207 / 10000000, 5361 / 1000000, 1787 / 250000, 95307 / 10000000, 127077 / 10000000, 169437 / 10000000, 56479 / 2500000],
        B' := 55207 / 100,
        cert := { m := 1104, r := 7 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (269 / 100) { m := 1126, r := 0, t := 1 } 564 0 0 1),
        ((1, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1106, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_m3_i0_r4_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid3_seventeen_W_P (some B_mid2_seventeen_W_P) caps_17_w17_2 chain_17_P_m3_i0_r4 = true := by
  decide +kernel

def chain_17_P_m3_i0_r5 : WIntervalChainRat := {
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
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 4 / 125, 11 / 250, 103 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 23 / 250],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 920607 / 100000000],
        B' := 63027 / 100,
        cert := { m := 1260, r := 27 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (899 / 100) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .pdd (51 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (149 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (35 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .pdd (203 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (261 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (303 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (367 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .pdd (433 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (417 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (497 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (289 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (70) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 7), .pdd (394 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 8), .pdd (971 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 9), .pdd (116) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 10), .pdd (135) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 7), .pdd (159) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 8), .pdd (197) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 9), .pdd (234) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 6), .pdd (1843 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 7), .pdd (236) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 8), .pdd (291) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 6), .pdd (551) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 7), .pdd (706) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 5), .pdd (685) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 6), .pdd (911) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    },
    {
      lamPrev := 61059000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 17 / 2000, 39 / 2000, 31 / 1000, 189 / 4000, 23 / 400, 27 / 400, 157 / 2000, 93 / 1000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 197 / 800000, 55909 / 50000000, 149091 / 100000000, 198789 / 100000000, 265053 / 100000000, 70681 / 20000000, 471207 / 100000000, 157069 / 25000000, 418851 / 50000000, 139617 / 12500000],
        B' := 15214 / 25,
        cert := { m := 1217, r := 3 / 25, t := 2 }
      },
      closures := [
        ((2, 14), .pdd (773 / 100) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 12), .pdd (143 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (31 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 10), .pdd (128 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (281 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (153 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((5, 8), .pdd (419 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (431 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (89 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (489 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .pdd (266 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 7), .pdd (883 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (90) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (463 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (478 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (105) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 6), .pdd (187) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 7), .pdd (186) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 8), .pdd (190) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 9), .pdd (195) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 10), .pdd (201) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 6), .pdd (371) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 7), .pdd (369) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 8), .pdd (376) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 9), .pdd (387) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 5), .pdd (684) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 6), .pdd (638) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 7), .pdd (634) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 8), .pdd (646) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 5), .pdd (1400) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 6), .pdd (1300) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 7), .pdd (1290) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 5), .pdd (3880) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 6), .pdd (3610) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    },
    {
      lamPrev := 4749200000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 29 / 2000, 27 / 1000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000],
        ds := [4271 / 100000000, 3991 / 5000000, 429 / 250000, 143 / 62500, 305067 / 100000000, 101689 / 25000000, 271171 / 50000000, 723123 / 100000000, 192833 / 20000000, 642777 / 50000000, 1714073 / 100000000],
        B' := 2829 / 5,
        cert := { m := 1131, r := 3 / 5, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (222 / 25) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 14), .pdd (183 / 20) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 10), .pdd (91 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 11), .pdd (187 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (96 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (197 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 9), .pdd (221 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (419 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (43) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (221 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((7, 6), .pdd (640) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 7), .pdd (531) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 8), .pdd (473) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 9), .pdd (438) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 10), .pdd (416) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 5), .pdd (1680) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 6), .pdd (1220) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 7), .pdd (1010) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 8), .pdd (897) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 9), .pdd (831) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 5), .pdd (3000) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 6), .pdd (2170) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 7), .pdd (1800) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 8), .pdd (1600) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 4), .pdd (9470) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 5), .pdd (5010) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 6), .pdd (3630) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 7), .pdd (3010) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 4), .pdd (14500) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 5), .pdd (7670) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 6), .pdd (5550) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    },
    {
      lamPrev := 31036000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 4249 / 2500000, 11331 / 5000000, 3777 / 1250000, 1259 / 312500, 26859 / 5000000, 8953 / 1250000, 95499 / 10000000, 31833 / 2500000, 169777 / 10000000],
        B' := 2729 / 5,
        cert := { m := 1091, r := 3 / 5, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (317 / 100) { m := 1131, r := 0, t := 1 } 566 0 0 1),
        ((1, 15), .pdd (13 / 4) { m := 1131, r := 0, t := 1 } 566 0 0 1),
        ((1, 16), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 12), .pdd (423 / 50) { m := 1131, r := 0, t := 1 } 566 0 0 1),
        ((2, 13), .pdd (863 / 100) { m := 1131, r := 0, t := 1 } 566 0 0 1),
        ((2, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 10), .pdd (21) { m := 1131, r := 0, t := 1 } 566 0 0 1),
        ((3, 11), .pdd (213 / 10) { m := 1131, r := 0, t := 1 } 566 0 0 1),
        ((3, 12), .pdd (217 / 10) { m := 1131, r := 0, t := 1 } 566 0 0 1),
        ((3, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1106, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_m3_i0_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid3_seventeen_W_P (some B_mid2_seventeen_W_P) caps_17_w17_2 chain_17_P_m3_i0_r5 = true := by
  decide +kernel

def chain_17_P_m3_i0_r6 : WIntervalChainRat := {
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
        Rs := [1 / 306, 7 / 1000, 33 / 2000, 53 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 27 / 400, 157 / 2000, 171 / 2000],
        ds := [4271 / 100000000, 7663 / 50000000, 89291 / 100000000, 72271 / 50000000, 192723 / 100000000, 64241 / 25000000, 342619 / 100000000, 228413 / 50000000, 304551 / 50000000, 101517 / 12500000],
        B' := 30161 / 50,
        cert := { m := 1206, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (659 / 100) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (54 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (121 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 10), .pdd (37 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (213 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (121 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((5, 9), .pdd (153 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (36) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (208 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .pdd (236 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (274 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (657 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (155 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (447 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 7), .pdd (903 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 8), .pdd (104) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 9), .pdd (124) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 10), .pdd (147) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 6), .pdd (187) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 7), .pdd (218) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 8), .pdd (250) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 9), .pdd (299) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 6), .pdd (359) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 7), .pdd (418) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 8), .pdd (480) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 5), .pdd (684) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 6), .pdd (796) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 7), .pdd (928) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    },
    {
      lamPrev := 1988600000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 200, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000],
        ds := [4271 / 100000000, 85719 / 100000000, 21711 / 12500000, 46317 / 20000000, 308781 / 100000000, 411709 / 100000000, 274473 / 50000000, 91491 / 12500000, 30497 / 3125000, 650603 / 50000000],
        B' := 55489 / 100,
        cert := { m := 1109, r := 39 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (21 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 14), .pdd (107 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 10), .pdd (111 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 11), .pdd (223 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (45 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (114 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 9), .pdd (541 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (537 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (269 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (543 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((5, 8), .pdd (127) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (123) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (122) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (122) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .dmax { m := 1106, r := 0, t := 1 }),
        ((6, 7), .pdd (314) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (273) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (264) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (262) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (262) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 6), .pdd (792) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 7), .pdd (638) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 8), .pdd (555) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 9), .pdd (536) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 10), .pdd (532) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 5), .pdd (2170) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 6), .pdd (1500) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 7), .pdd (1210) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 8), .pdd (1050) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 9), .pdd (1020) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 5), .pdd (3870) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 6), .pdd (2690) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 7), .pdd (2160) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 8), .pdd (1880) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 4), .pdd (13000) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 5), .pdd (6480) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 6), .pdd (4490) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 7), .pdd (3620) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    },
    {
      lamPrev := 6744000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 8583 / 5000000, 22889 / 10000000, 30519 / 10000000, 10173 / 2500000, 3391 / 625000, 36171 / 5000000, 12057 / 1250000, 128609 / 10000000],
        B' := 13389 / 25,
        cert := { m := 1071, r := 3 / 25, t := 2 }
      },
      closures := [
        ((1, 14), .pdd (48 / 25) { m := 1109, r := 0, t := 1 } 555 0 0 1),
        ((1, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 12), .pdd (467 / 100) { m := 1109, r := 0, t := 1 } 555 0 0 1),
        ((2, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1106, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_m3_i0_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid3_seventeen_W_P (some B_mid2_seventeen_W_P) caps_17_w17_2 chain_17_P_m3_i0_r6 = true := by
  decide +kernel

def chain_17_P_m3_i0_r7 : WIntervalChainRat := {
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
        Rs := [1 / 306, 1 / 100, 41 / 2000, 31 / 1000, 47 / 1000, 23 / 400, 31 / 500, 157 / 2000, 43 / 500],
        ds := [4271 / 100000000, 8931 / 25000000, 128087 / 100000000, 201357 / 100000000, 268477 / 100000000, 35797 / 10000000, 238647 / 50000000, 636393 / 100000000, 212131 / 25000000],
        B' := 56027 / 100,
        cert := { m := 1120, r := 27 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (749 / 100) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 11), .pdd (139 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (15) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (16) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 10), .pdd (287 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (156 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (337 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((5, 8), .pdd (83 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (459 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (252 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (547 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .pdd (59) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 7), .pdd (396 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (442 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (489 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (107) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (117) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 6), .pdd (188) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 7), .pdd (206) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 8), .pdd (229) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 9), .pdd (254) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 10), .pdd (278) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 6), .pdd (302) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 7), .pdd (331) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 8), .pdd (369) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 9), .pdd (409) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 5), .pdd (685) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 6), .pdd (665) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 7), .pdd (728) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 8), .pdd (813) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    },
    {
      lamPrev := 9912800000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 23337 / 10000000, 7779 / 2500000, 2593 / 625000, 27659 / 5000000, 36879 / 5000000, 19669 / 2000000],
        B' := 52253 / 100,
        cert := { m := 1045, r := 3 / 50, t := 2 }
      },
      closures := [
        ((1, 14), .pdd (131 / 50) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((1, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 12), .pdd (27 / 4) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((2, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 10), .pdd (159 / 10) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((3, 11), .pdd (83 / 5) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((3, 12), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 9), .pdd (183 / 5) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((4, 10), .pdd (192 / 5) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((4, 11), .pdd (401 / 10) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((4, 12), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((5, 8), .pdd (787 / 10) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((5, 9), .pdd (829 / 10) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((5, 10), .pdd (87) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((5, 11), .pdd (909 / 10) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((5, 12), .dmax { m := 1106, r := 0, t := 1 }),
        ((7, 6), .pdd (313) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((7, 7), .pdd (325) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((7, 8), .pdd (344) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((7, 9), .pdd (362) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((7, 10), .pdd (380) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((8, 5), .pdd (635) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((8, 6), .pdd (595) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((8, 7), .pdd (617) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((8, 8), .pdd (653) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((8, 9), .pdd (688) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((9, 5), .pdd (1130) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((9, 6), .pdd (1060) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((9, 7), .pdd (1100) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((9, 8), .pdd (1170) { m := 1120, r := 0, t := 1 } 561 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_m3_i0_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid3_seventeen_W_P (some B_mid2_seventeen_W_P) caps_17_w17_2 chain_17_P_m3_i0_r7 = true := by
  decide +kernel

def chain_17_P_m3_i0_r8 : WIntervalChainRat := {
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
        Rs := [1 / 306, 7 / 500, 13 / 500, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000],
        ds := [4271 / 100000000, 1853 / 2500000, 1141 / 625000, 121707 / 50000000, 324553 / 100000000, 216369 / 50000000, 115397 / 20000000, 384657 / 50000000],
        B' := 13324 / 25,
        cert := { m := 1065, r := 23 / 25, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (883 / 100) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 14), .pdd (228 / 25) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 10), .pdd (91 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 11), .pdd (94 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (193 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (199 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 9), .pdd (197 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (202 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (83 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (214 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((5, 8), .pdd (439 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (893 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (183 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (941 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .dmax { m := 1106, r := 0, t := 1 }),
        ((6, 7), .pdd (188) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (189) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (192) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (197) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (202) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 6), .pdd (395) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 7), .pdd (383) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 8), .pdd (384) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 9), .pdd (390) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 10), .pdd (400) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 5), .pdd (839) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 6), .pdd (751) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 7), .pdd (727) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 8), .pdd (728) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 9), .pdd (741) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_m3_i0_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid3_seventeen_W_P (some B_mid2_seventeen_W_P) caps_17_w17_2 chain_17_P_m3_i0_r8 = true := by
  decide +kernel

def chain_17_P_m3_i0_r9 : WIntervalChainRat := {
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
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 2403 / 1000000, 801 / 250000, 267 / 62500, 89 / 15625],
        B' := 50811 / 100,
        cert := { m := 1016, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 12), .pdd (72 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 13), .pdd (141 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 10), .pdd (202 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 11), .pdd (192 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (37) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 9), .pdd (105) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (488 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (463 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((5, 8), .pdd (265) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (238) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (221) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (210) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .dmax { m := 1106, r := 0, t := 1 }),
        ((6, 7), .pdd (665) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (569) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (512) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (476) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (451) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 6), .pdd (1720) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 7), .pdd (1350) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 8), .pdd (1160) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 9), .pdd (1040) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 10), .pdd (967) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_m3_i0_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid3_seventeen_W_P (some B_mid2_seventeen_W_P) caps_17_w17_2 chain_17_P_m3_i0_r9 = true := by
  decide +kernel

def chain_17_P_m3_i0_r10 : WIntervalChainRat := {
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
        ((1, 14), .pdd (429 / 50) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((1, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 12), .pdd (55 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 10), .pdd (883 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 11), .pdd (779 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 9), .pdd (251) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (213) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (188) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((5, 8), .pdd (707) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (569) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (484) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (427) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .dmax { m := 1106, r := 0, t := 1 }),
        ((6, 7), .pdd (2040) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (1520) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (1220) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (1040) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (917) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_m3_i0_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid3_seventeen_W_P (some B_mid2_seventeen_W_P) caps_17_w17_2 chain_17_P_m3_i0_r10 = true := by
  decide +kernel

def chain_17_P_m3_i0_r11 : WIntervalChainRat := {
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
        Rs := [1 / 125, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000],
        ds := [2559 / 10000000, 5939 / 5000000, 437 / 250000, 973 / 400000, 33049 / 10000000],
        B' := 13188 / 25,
        cert := { m := 1055, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 14), .pdd (149 / 20) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((1, 15), .pdd (36 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((1, 16), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 12), .pdd (108 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 13), .pdd (102 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 10), .pdd (329 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 11), .pdd (597 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (277 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 9), .pdd (181) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (159) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (144) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .dmax { m := 1106, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1106, r := 0, t := 1 }),
        ((5, 8), .pdd (487) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (409) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (360) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (327) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .dmax { m := 1106, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_m3_i0_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_mid3_seventeen_W_P (some B_mid2_seventeen_W_P) caps_17_w17_2 chain_17_P_m3_i0_r11 = true := by
  decide +kernel

private def Wlo_17_P_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_17_P_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 17 / 2

private def capsOf_17_P_m3 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_17_w17_2

private def chainOf_17_P_m3 (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_17_P_m3_i0_r4
  | _, 1 => chain_17_P_m3_i0_r5
  | _, 2 => chain_17_P_m3_i0_r6
  | _, 3 => chain_17_P_m3_i0_r7
  | _, 4 => chain_17_P_m3_i0_r8
  | _, 5 => chain_17_P_m3_i0_r9
  | _, 6 => chain_17_P_m3_i0_r10
  | _, _ => chain_17_P_m3_i0_r11

private def ivList_17_P_m3 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_seventeen_W_P_m3
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 17 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid3_seventeen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_seventeen_W_P primes_seventeen_W_P
    537 0 0 1 modulus_seventeen_W_P primes_seventeen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_P.toFinset, q) = NQ_seventeen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_P_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 17) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_seventeen_W_P) (Q := primes_seventeen_W_P.toFinset) (facs := facsBase17)
    (tab := GcdShiftGen.dmaxTable 17) (Mn := StagedCells.sharpM_17)
    (B_mid := B_mid3_seventeen_W_P) (B_prior := (some B_mid2_seventeen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_17_ok hdvd GcdShiftGen.checkDmaxTable_17_ok sharpM_17_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_seventeen_W_P_m2 hprev hprime_divs v hv hprim)
    ivList_17_P_m3 Wlo_17_P_m3 Whi_17_P_m3 capsOf_17_P_m3 (fun _ => Fin 8) chainOf_17_P_m3
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_17_P_m3], by norm_num [Wlo_17_P_m3]; linarith, by norm_num [Whi_17_P_m3]; linarith⟩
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
    · have hrcap : scCap17 r a ≤ (chainOf_17_P_m3 iv ⟨r - 4, by omega⟩).Dcell := by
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
      have hr_eq : (chainOf_17_P_m3 iv ⟨r - 4, by omega⟩).r = r := by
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
    · have hr_eq : (chainOf_17_P_m3 iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_17_P_m3 iv ⟨7, by omega⟩).Dcell = 34271896307633 := by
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
      · rw [show chainOf_17_P_m3 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_17_P_m3_i0_r4 from rfl]; dsimp only [chain_17_P_m3_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (4863 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P_m3 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_17_P_m3_i0_r5 from rfl]; dsimp only [chain_17_P_m3_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1916 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P_m3 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_17_P_m3_i0_r6 from rfl]; dsimp only [chain_17_P_m3_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P_m3 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_17_P_m3_i0_r7 from rfl]; dsimp only [chain_17_P_m3_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P_m3 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_17_P_m3_i0_r8 from rfl]; dsimp only [chain_17_P_m3_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P_m3 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_17_P_m3_i0_r9 from rfl]; dsimp only [chain_17_P_m3_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P_m3 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_17_P_m3_i0_r10 from rfl]; dsimp only [chain_17_P_m3_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (347 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P_m3 ⟨0, hiv⟩ ⟨7, hck⟩ = chain_17_P_m3_i0_r11 from rfl]; dsimp only [chain_17_P_m3_i0_r11]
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
        (by simpa [capsOf_17_P_m3, caps_17_w17_2] using hRle) (by simpa [capsOf_17_P_m3, caps_17_w17_2] using hcap_ne) s hs
      simpa [Whi_17_P_m3] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_17_P_m3_i0_r4_ok
      · exact chain_17_P_m3_i0_r5_ok
      · exact chain_17_P_m3_i0_r6_ok
      · exact chain_17_P_m3_i0_r7_ok
      · exact chain_17_P_m3_i0_r8_ok
      · exact chain_17_P_m3_i0_r9_ok
      · exact chain_17_P_m3_i0_r10_ok
      · exact chain_17_P_m3_i0_r11_ok

def caps_17_w25_16_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (77, 2000), (199, 4000), (247, 4000), (3, 40), (357, 4000), (21, 200), (49, 400), (57, 400), (83, 500), (97, 500), (229, 1000), (1107, 4000), (0, 1)]
def caps_17_w25_16 : List ℚ := ratCapsToList caps_17_w25_16_pairs
theorem caps_17_w25_16_ok : checkRatCapsNatDyadic 17 2048 25 16 caps_17_w25_16_pairs = true := by
  decide +kernel

def chain_17_P_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 2924680 / 4863,
  Dcell := 253,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126, 1 / 9],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000, 377891 / 20000000],
    B' := 133667 / 200,
    cert := { m := 1336, r := 67 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 6829200000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 80, 23 / 1000, 31 / 1000, 83 / 2000, 1 / 20, 123 / 2000, 77 / 1000, 157 / 2000, 37 / 400, 1 / 9],
        ds := [4271 / 100000000, 1877 / 12500000, 8641 / 20000000, 123347 / 100000000, 164463 / 100000000, 43857 / 20000000, 14619 / 5000000, 389841 / 100000000, 129947 / 25000000, 693051 / 100000000, 14961 / 1562500, 75781 / 5000000],
        B' := 128589 / 200,
        cert := { m := 1285, r := 89 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (227 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (89 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (67 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (91 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (547 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (53 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (491 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (403 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (499 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (231 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (89 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (157 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (88 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (569 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 344470000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 9 / 500, 31 / 1000, 39 / 1000, 13 / 250, 123 / 2000, 157 / 2000, 167 / 2000, 51 / 500, 51 / 500, 237 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 107089 / 100000000, 14847 / 10000000, 197961 / 100000000, 65987 / 25000000, 351931 / 100000000, 234621 / 50000000, 625657 / 100000000, 83421 / 10000000, 27807 / 2500000, 1483041 / 100000000],
        B' := 124293 / 200,
        cert := { m := 1242, r := 93 / 100, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (119 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (74 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (201 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (539 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (551 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (763 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (129 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (121 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (793 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (44 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (191 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (213 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (491 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (37 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (619 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (143 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (269 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (202 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 27516000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 77 / 2000, 199 / 4000, 247 / 4000, 3 / 40, 357 / 4000, 51 / 500, 29 / 250, 137 / 1000, 137 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 148357 / 100000000, 19781 / 10000000, 263747 / 100000000, 351663 / 100000000, 93777 / 20000000, 31259 / 5000000, 416787 / 50000000, 1111433 / 100000000, 1481911 / 100000000, 987941 / 50000000],
        B' := 58923 / 100,
        cert := { m := 1178, r := 23 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (143 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (137 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (187 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (121 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (153 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (39 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 7), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (199 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (147 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (201 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (26 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (329 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 6), .pdd (127 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (49 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (403 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (119 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (407 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (21 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (241 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (116 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (381 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (56 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (77 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (173 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (431 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (831 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (137 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (101 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (319 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (397 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (153 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (126 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (111 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (69 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (133 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (201 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (777 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (193 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (511 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (99 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 620260000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 77 / 2000, 199 / 4000, 247 / 4000, 3 / 40, 357 / 4000, 21 / 200, 49 / 400, 57 / 400, 83 / 500],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 6841 / 2500000, 38659 / 10000000, 25773 / 5000000, 8591 / 1250000, 45819 / 5000000, 15273 / 1250000, 5091 / 312500, 1697 / 78125, 289961 / 10000000],
        B' := 108819 / 200,
        cert := { m := 1088, r := 19 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (109 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (39 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (62 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (399 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((9, 4), .pdd (63 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (139 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (95 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (70) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (941 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (199 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (219 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (374 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (110) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 3), .pdd (161 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (29) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (637 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (109) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 3), .pdd (851 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (383 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (843 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 3064900000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 77 / 2000, 199 / 4000, 247 / 4000, 3 / 40, 357 / 4000, 21 / 200, 49 / 400, 57 / 400, 83 / 500],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 6841 / 2500000, 38659 / 10000000, 25773 / 5000000, 8591 / 1250000, 45819 / 5000000, 15273 / 1250000, 5091 / 312500, 1697 / 78125, 289961 / 10000000],
        B' := 106659 / 200,
        cert := { m := 1066, r := 59 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (103 / 100) { m := 1088, r := 0, t := 1 } 545 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i0_r4_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w25_16 chain_17_P_i0_r4 = true := by
  decide +kernel

def chain_17_P_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 6206275 / 479,
  Dcell := 4295,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 132139 / 200,
    cert := { m := 1321, r := 39 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 2190500000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 17 / 500, 19 / 400, 113 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 169653 / 10000000],
        B' := 62507 / 100,
        cert := { m := 1250, r := 7 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (267 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (29 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (187 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (293 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (429 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (1167 / 1000) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (21 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (529 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (127 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (229 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (184 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (76 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (323 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (58 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (957 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (497 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (27 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (69 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (138 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 33134000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 47 / 2000, 3 / 80, 49 / 1000, 123 / 2000, 3 / 40, 43 / 500, 51 / 500, 51 / 500, 53 / 400],
        ds := [4271 / 100000000, 44123 / 100000000, 38129 / 25000000, 40671 / 20000000, 13557 / 5000000, 4519 / 1250000, 482027 / 100000000, 642703 / 100000000, 428469 / 50000000, 142823 / 12500000, 2860613 / 100000000],
        B' := 1149 / 2,
        cert := { m := 1149, r := 0, t := 1 }
      },
      closures := [
        ((2, 14), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (3) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (81 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (49 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (343 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (481 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (639 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (19 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (161 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (122 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (341 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (239 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (44 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (89 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (151 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (183 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (64 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (351 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (707 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (12) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (91 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (11 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (291 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (117 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (199 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (6) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (159 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (32) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (287 / 200) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (609 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (161 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 86397000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 77 / 2000, 199 / 4000, 247 / 4000, 3 / 40, 357 / 4000, 21 / 200, 49 / 400, 57 / 400],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 6841 / 2500000, 38659 / 10000000, 25773 / 5000000, 8591 / 1250000, 45819 / 5000000, 15273 / 1250000, 5091 / 312500, 1697 / 78125],
        B' := 53231 / 100,
        cert := { m := 1064, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (13 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (121 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (98 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (117 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (136 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (397 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (228 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (109 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 7), .pdd (58 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (72 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (171 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (98 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (117 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 6), .pdd (89 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (118 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (146 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (173 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (397 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (237 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (206 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (302 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (799 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (989 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (117) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 4), .pdd (79 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (346 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (102) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (134) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (166) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (311 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (109) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (160) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (211) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 3), .pdd (147 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (181 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (159) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (233) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i0_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w25_16 chain_17_P_i0_r5 = true := by
  decide +kernel

def chain_17_P_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 124108160 / 501,
  Dcell := 64416,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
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
        Rs := [1 / 306, 3 / 400, 7 / 400, 57 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 3 / 40, 157 / 2000, 97 / 1000],
        ds := [4271 / 100000000, 9113 / 50000000, 9999 / 10000000, 33807 / 20000000, 225381 / 100000000, 75127 / 25000000, 200339 / 50000000, 267119 / 50000000, 356159 / 50000000, 129857 / 10000000],
        B' := 117763 / 200,
        cert := { m := 1177, r := 63 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (3 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (171 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (161 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (38 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (247 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (26 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (9 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (163 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (159 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (173 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (154 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (309 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (111 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (81 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (799 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (79 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (231 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (57 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 365090000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 77 / 2000, 199 / 4000, 247 / 4000, 3 / 40, 357 / 4000, 21 / 200, 49 / 400],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 6841 / 2500000, 9759 / 2500000, 52049 / 10000000, 69399 / 10000000, 92533 / 10000000, 61689 / 5000000, 20563 / 1250000],
        B' := 53213 / 100,
        cert := { m := 1064, r := 13 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (147 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (43 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (199 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (63 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (313 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (377 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (221 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (453 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (587 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (729 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (877 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 7), .pdd (131 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (179 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (487 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (63 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (157 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 6), .pdd (351 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (53 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (29 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (197 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (128 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (317 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (133 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (137 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (373 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (483 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (67 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (119 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (359 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (491 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (334 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 4), .pdd (39 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (113 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (399 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (302 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (413 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (77 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (178 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (629 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (951 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i0_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w25_16 chain_17_P_i0_r6 = true := by
  decide +kernel

def chain_17_P_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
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
        Rs := [1 / 306, 21 / 2000, 9 / 400, 67 / 2000, 49 / 1000, 123 / 2000, 7 / 100, 157 / 2000, 99 / 1000],
        ds := [4271 / 100000000, 2489 / 6250000, 9899 / 6250000, 29327 / 12500000, 156411 / 50000000, 52137 / 12500000, 556129 / 100000000, 370753 / 50000000, 727677 / 50000000],
        B' := 109291 / 200,
        cert := { m := 1092, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (27 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (149 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (48 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (119 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (117 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (177 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (249 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (333 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (427 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (127 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (321 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (113 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (151 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (131 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (63 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (421 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (319 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (899 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (63 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (73 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (28 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (187 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (71 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (158 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (121 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (203 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (131 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (77 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (223 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (171 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 1952400000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 77 / 2000, 199 / 4000, 247 / 4000, 3 / 40, 357 / 4000, 21 / 200],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 6841 / 2500000, 39583 / 10000000, 26389 / 5000000, 70371 / 10000000, 93829 / 10000000, 62553 / 5000000],
        B' := 102189 / 200,
        cert := { m := 1021, r := 89 / 100, t := 8 }
      },
      closures := [
        ((1, 14), .pdd (131 / 100) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (149 / 50) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((2, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (293 / 50) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((3, 11), .pdd (169 / 25) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((3, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (23 / 2) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 10), .pdd (68 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 11), .pdd (157 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 7), .pdd (76 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((5, 8), .pdd (199 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((5, 9), .pdd (247 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((5, 10), .pdd (293 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((5, 11), .pdd (169 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 6), .pdd (22) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((6, 7), .pdd (154 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((6, 8), .pdd (202 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((6, 9), .pdd (499 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((6, 10), .pdd (593 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((6, 11), .pdd (137 / 2) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 6), .pdd (208 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 7), .pdd (583 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 8), .pdd (382 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 9), .pdd (472 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 10), .pdd (112) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 5), .pdd (254 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 6), .pdd (149 / 2) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 7), .pdd (104) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 8), .pdd (137) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 9), .pdd (169) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 4), .pdd (47) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 5), .pdd (427 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 6), .pdd (125) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 7), .pdd (176) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 8), .pdd (230) { m := 1092, r := 0, t := 1 } 547 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i0_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w25_16 chain_17_P_i0_r7 = true := by
  decide +kernel

def chain_17_P_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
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
        Rs := [1 / 306, 3 / 200, 113 / 4000, 77 / 2000, 199 / 4000, 247 / 4000, 3 / 40, 357 / 4000],
        ds := [4271 / 100000000, 85719 / 100000000, 107753 / 50000000, 143671 / 50000000, 79417 / 20000000, 133539 / 25000000, 712209 / 100000000, 949613 / 100000000],
        B' := 104363 / 200,
        cert := { m := 1043, r := 63 / 100, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 10), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (241 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (47 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (267 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (89 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (227 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 7), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (66 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (81 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (573 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (191 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (244 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 6), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (31 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (267 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (41 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (58 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (31 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (143 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (293 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (101 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (31 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (219 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (189 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (128 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (21 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (181 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (139 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i0_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w25_16 chain_17_P_i0_r8 = true := by
  decide +kernel

def chain_17_P_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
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
        Rs := [1 / 200, 19 / 1000, 113 / 4000, 77 / 2000, 199 / 4000, 247 / 4000, 3 / 40],
        ds := [999 / 10000000, 13251 / 10000000, 4417 / 2500000, 6841 / 2500000, 9927 / 2500000, 26757 / 5000000, 7247 / 1000000],
        B' := 19981 / 40,
        cert := { m := 999, r := 1 / 20, t := 2 }
      },
      closures := [
        ((1, 15), .pdd (27 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (159 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (37 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (19 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (251 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (129 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (397 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (947 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 7), .pdd (27 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (159 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (54 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (139 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (171 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 6), .pdd (329 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (109 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (161 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (219 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (281 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (69 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (62 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (207 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (152 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (207 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (531 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i0_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w25_16 chain_17_P_i0_r9 = true := by
  decide +kernel

def chain_17_P_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 476003003915300 / 347,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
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
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 77 / 2000, 199 / 4000, 247 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 6841 / 2500000, 9927 / 2500000, 26757 / 5000000],
        B' := 99721 / 200,
        cert := { m := 997, r := 21 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (73 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (153 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (339 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (152 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (697 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (196 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (12) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (71 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (81 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 7), .pdd (83 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (213 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (259 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (152 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (349 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 6), .pdd (122 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (337 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (431 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (262 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (308 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (353 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i0_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w25_16 chain_17_P_i0_r10 = true := by
  decide +kernel

def chain_17_P_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 792366242632474960 / 179,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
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
        Rs := [9 / 1000, 19 / 1000, 113 / 4000, 77 / 2000, 199 / 4000],
        ds := [3239 / 10000000, 5599 / 5000000, 437 / 250000, 6841 / 2500000, 9927 / 2500000],
        B' := 104691 / 200,
        cert := { m := 1046, r := 91 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (61 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (27 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (216 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (21 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (62 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 7), .pdd (54 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (73 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (93 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (113 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (133 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i0_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w25_16 chain_17_P_i0_r11 = true := by
  decide +kernel

def caps_17_w7_4_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (153, 4000), (197, 4000), (49, 800), (297, 4000), (177, 2000), (13, 125), (243, 2000), (113, 800), (657, 4000), (24, 125), (227, 1000), (137, 500), (0, 1)]
def caps_17_w7_4 : List ℚ := ratCapsToList caps_17_w7_4_pairs
theorem caps_17_w7_4_ok : checkRatCapsNatDyadic 17 2048 7 4 caps_17_w7_4_pairs = true := by
  decide +kernel

def chain_17_P_i1_r4 : WIntervalChainRat := {
  r := 4,
  X := 14623400 / 25371,
  Dcell := 253,
  W_lo := 25 / 16,
  W_hi := 7 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126, 1 / 9],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000, 377891 / 20000000],
    B' := 26719 / 40,
    cert := { m := 1335, r := 19 / 20, t := 6 }
  },
  steps := [
    {
      lamPrev := 6829200000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 80, 23 / 1000, 31 / 1000, 83 / 2000, 1 / 20, 123 / 2000, 77 / 1000, 157 / 2000, 37 / 400, 1 / 9],
        ds := [4271 / 100000000, 1877 / 12500000, 8641 / 20000000, 123347 / 100000000, 164463 / 100000000, 43857 / 20000000, 14619 / 5000000, 389841 / 100000000, 129947 / 25000000, 693051 / 100000000, 14961 / 1562500, 75781 / 5000000],
        B' := 128517 / 200,
        cert := { m := 1285, r := 17 / 100, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (227 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (89 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (67 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (91 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (547 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (53 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (491 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (403 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (499 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (231 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (89 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (157 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (88 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (569 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 344470000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 9 / 500, 31 / 1000, 39 / 1000, 13 / 250, 123 / 2000, 157 / 2000, 167 / 2000, 51 / 500, 51 / 500, 237 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 107089 / 100000000, 14847 / 10000000, 197961 / 100000000, 65987 / 25000000, 351931 / 100000000, 234621 / 50000000, 625657 / 100000000, 83421 / 10000000, 27807 / 2500000, 1483041 / 100000000],
        B' := 124221 / 200,
        cert := { m := 1242, r := 21 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (119 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (74 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (201 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (539 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (551 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (763 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (129 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (121 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (793 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (44 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (191 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (213 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (491 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (37 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (619 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (143 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (269 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (202 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 27516000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 153 / 4000, 197 / 4000, 49 / 800, 297 / 4000, 177 / 2000, 51 / 500, 29 / 250, 137 / 1000, 137 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 148357 / 100000000, 19781 / 10000000, 263747 / 100000000, 351663 / 100000000, 93777 / 20000000, 31259 / 5000000, 416787 / 50000000, 1111433 / 100000000, 1481911 / 100000000, 987941 / 50000000],
        B' := 58887 / 100,
        cert := { m := 1177, r := 37 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (143 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (69 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (189 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (61 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (309 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (393 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 7), .pdd (123 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (203 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (299 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (409 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (53 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (67 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (5 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (41 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (121 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (207 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (107 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (247 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (119 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (781 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (23 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (79 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (177 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (441 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (851 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (14) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (103 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (319 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (397 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (153 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (126 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (111 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (69 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (133 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (201 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (777 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (193 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (511 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (99 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 620260000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 153 / 4000, 197 / 4000, 49 / 800, 297 / 4000, 177 / 2000, 13 / 125, 243 / 2000, 113 / 800, 657 / 4000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 26597 / 10000000, 18921 / 5000000, 50457 / 10000000, 67277 / 10000000, 89703 / 10000000, 29901 / 2500000, 9967 / 625000, 21263 / 1000000, 283507 / 10000000],
        B' := 109087 / 200,
        cert := { m := 1090, r := 87 / 100, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (109 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (39 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (62 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (399 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((9, 4), .pdd (13) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (287 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (489 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (361 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (969 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (41 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (451 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (77) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (113) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 3), .pdd (333 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (30) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (659 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (113) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 3), .pdd (89 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (401 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (881 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 3744800000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 153 / 4000, 197 / 4000, 49 / 800, 297 / 4000, 177 / 2000, 13 / 125, 243 / 2000, 113 / 800, 657 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 26597 / 10000000, 18921 / 5000000, 50457 / 10000000, 67277 / 10000000, 89703 / 10000000, 29901 / 2500000, 9967 / 625000, 21263 / 1000000, 283507 / 10000000],
        B' := 106927 / 200,
        cert := { m := 1069, r := 27 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (109 / 100) { m := 1090, r := 0, t := 1 } 546 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i1_r4_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_4 chain_17_P_i1_r4 = true := by
  decide +kernel

def chain_17_P_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 6206275 / 479,
  Dcell := 4295,
  W_lo := 25 / 16,
  W_hi := 7 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 132139 / 200,
    cert := { m := 1321, r := 39 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 2190500000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 17 / 500, 19 / 400, 113 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 169653 / 10000000],
        B' := 62507 / 100,
        cert := { m := 1250, r := 7 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (267 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (29 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (187 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (293 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (429 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (1167 / 1000) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (21 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (529 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (127 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (229 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (184 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (76 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (323 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (58 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (957 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (497 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (27 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (69 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (138 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 33134000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 47 / 2000, 3 / 80, 49 / 1000, 49 / 800, 297 / 4000, 43 / 500, 51 / 500, 51 / 500, 53 / 400],
        ds := [4271 / 100000000, 44123 / 100000000, 38129 / 25000000, 40671 / 20000000, 13557 / 5000000, 4519 / 1250000, 482027 / 100000000, 642703 / 100000000, 428469 / 50000000, 142823 / 12500000, 2860613 / 100000000],
        B' := 1149 / 2,
        cert := { m := 1149, r := 0, t := 1 }
      },
      closures := [
        ((2, 14), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (3) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (81 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (49 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (343 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (481 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (639 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (191 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (13 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (123 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (172 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (241 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (181 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (73 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (619 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (469 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (131 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (351 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (707 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (12) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (91 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (11 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (291 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (117 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (199 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (6) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (159 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (32) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (287 / 200) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (609 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (161 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 86397000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 153 / 4000, 197 / 4000, 49 / 800, 297 / 4000, 177 / 2000, 13 / 125, 243 / 2000, 113 / 800],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 26597 / 10000000, 3797 / 1000000, 50627 / 10000000, 67503 / 10000000, 22501 / 2500000, 60003 / 5000000, 20001 / 1250000, 6667 / 312500],
        B' := 26681 / 50,
        cert := { m := 1067, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (13 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (121 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (98 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (117 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (136 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (401 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (921 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (11) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 7), .pdd (119 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (147 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (87 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (119 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((8, 5), .pdd (421 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (309 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (409 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (101) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (120) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 4), .pdd (407 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (713 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (105) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (138) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (171) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (64) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (112) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (165) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (218) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 3), .pdd (152 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (937 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (164) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (241) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i1_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_4 chain_17_P_i1_r5 = true := by
  decide +kernel

def chain_17_P_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 124108160 / 501,
  Dcell := 64416,
  W_lo := 25 / 16,
  W_hi := 7 / 4,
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
        Rs := [1 / 306, 3 / 400, 7 / 400, 57 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 3 / 40, 157 / 2000, 97 / 1000],
        ds := [4271 / 100000000, 9113 / 50000000, 9999 / 10000000, 33807 / 20000000, 225381 / 100000000, 75127 / 25000000, 200339 / 50000000, 267119 / 50000000, 356159 / 50000000, 129857 / 10000000],
        B' := 117763 / 200,
        cert := { m := 1177, r := 63 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (3 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (171 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (161 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (38 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (247 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (26 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (9 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (163 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (159 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (173 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (154 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (309 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (111 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (81 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (799 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (79 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (231 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (57 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 365090000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 153 / 4000, 197 / 4000, 49 / 800, 297 / 4000, 177 / 2000, 13 / 125, 243 / 2000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 26597 / 10000000, 9597 / 2500000, 3199 / 625000, 34123 / 5000000, 18199 / 2000000, 121327 / 10000000, 16177 / 1000000],
        B' := 21329 / 40,
        cert := { m := 1066, r := 9 / 20, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (147 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (43 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (199 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (63 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (313 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (377 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (221 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (457 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (593 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (184 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (177 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 7), .pdd (533 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (729 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (991 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (64 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (16) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (54 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (74 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (201 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (26) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (323 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (68 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (41 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (281 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (191 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (99 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (69 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (243 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (184 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (503 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (342 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 4), .pdd (101 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (233 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (206 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (311 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (851 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (79 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (183 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (324 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (489 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i1_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_4 chain_17_P_i1_r6 = true := by
  decide +kernel

def chain_17_P_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 25 / 16,
  W_hi := 7 / 4,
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
        Rs := [1 / 306, 21 / 2000, 9 / 400, 67 / 2000, 49 / 1000, 49 / 800, 7 / 100, 157 / 2000, 99 / 1000],
        ds := [4271 / 100000000, 2489 / 6250000, 9899 / 6250000, 29327 / 12500000, 156411 / 50000000, 52137 / 12500000, 556129 / 100000000, 370753 / 50000000, 727677 / 50000000],
        B' := 109291 / 200,
        cert := { m := 1092, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (27 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (149 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (48 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (119 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (117 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (177 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (249 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (333 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (427 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (127 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (321 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (113 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (151 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (127 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (17 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (643 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (907 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (63 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (73 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (28 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (187 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (71 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (158 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (121 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (203 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (131 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (77 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (223 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (171 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 1952400000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 153 / 4000, 197 / 4000, 49 / 800, 297 / 4000, 177 / 2000, 13 / 125],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 26597 / 10000000, 1203 / 312500, 25887 / 5000000, 69033 / 10000000, 18409 / 2000000, 122727 / 10000000],
        B' := 12802 / 25,
        cert := { m := 1024, r := 4 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (131 / 100) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (149 / 50) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((2, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (293 / 50) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((3, 11), .pdd (169 / 25) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((3, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (58 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 10), .pdd (69 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 11), .pdd (159 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 7), .pdd (31 / 2) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((5, 8), .pdd (203 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((5, 9), .pdd (251 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((5, 10), .pdd (149 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((5, 11), .pdd (172 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((7, 6), .pdd (213 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 7), .pdd (597 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 8), .pdd (783 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 9), .pdd (484 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 10), .pdd (115) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 5), .pdd (52) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 6), .pdd (763 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 7), .pdd (107) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 8), .pdd (140) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 9), .pdd (173) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 4), .pdd (97 / 2) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 5), .pdd (88) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 6), .pdd (129) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 7), .pdd (181) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 8), .pdd (237) { m := 1092, r := 0, t := 1 } 547 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i1_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_4 chain_17_P_i1_r7 = true := by
  decide +kernel

def chain_17_P_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 25 / 16,
  W_hi := 7 / 4,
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
        Rs := [1 / 306, 3 / 200, 113 / 4000, 153 / 4000, 197 / 4000, 49 / 800, 297 / 4000, 177 / 2000],
        ds := [4271 / 100000000, 85719 / 100000000, 212217 / 100000000, 282957 / 100000000, 384961 / 100000000, 263001 / 50000000, 701337 / 100000000, 935117 / 100000000],
        B' := 104547 / 200,
        cert := { m := 1045, r := 47 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 10), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (241 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (19 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (269 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (359 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (229 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 7), .pdd (39 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (67 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (103 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (583 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (389 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (993 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (63 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (543 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (417 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (157 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (293 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (103 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (159 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (45 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (131 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (107 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (37 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (142 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i1_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_4 chain_17_P_i1_r8 = true := by
  decide +kernel

def chain_17_P_i1_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 25 / 16,
  W_hi := 7 / 4,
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
        Rs := [1 / 200, 19 / 1000, 113 / 4000, 153 / 4000, 197 / 4000, 49 / 800, 297 / 4000],
        ds := [999 / 10000000, 13251 / 10000000, 4417 / 2500000, 26597 / 10000000, 1203 / 312500, 52923 / 10000000, 17641 / 2500000],
        B' := 10007 / 20,
        cert := { m := 1000, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (27 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (159 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (37 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (19 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (507 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (651 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (801 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (239 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 7), .pdd (11 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (809 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (11) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (141 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (87 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (111 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (82 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (111 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (57 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (351 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (64 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (106 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (156 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (212 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (272 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i1_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_4 chain_17_P_i1_r9 = true := by
  decide +kernel

def chain_17_P_i1_r10 : WIntervalChainRat := {
  r := 10,
  X := 952006007830600 / 1827,
  Dcell := 16470692177,
  W_lo := 25 / 16,
  W_hi := 7 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 2901 / 5,
    cert := { m := 1160, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 153 / 4000, 197 / 4000, 49 / 800],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 26597 / 10000000, 1203 / 312500, 26517 / 5000000],
        B' := 12274 / 25,
        cert := { m := 981, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (73 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (153 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (339 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (152 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (697 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (196 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (61 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (143 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (82 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 7), .pdd (169 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (108 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (263 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (31) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (71 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (171 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (219 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (533 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (627 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (359 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i1_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_4 chain_17_P_i1_r10 = true := by
  decide +kernel

def chain_17_P_i1_r11 : WIntervalChainRat := {
  r := 11,
  X := 3961831213162374800 / 2357,
  Dcell := 34271896307633,
  W_lo := 25 / 16,
  W_hi := 7 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 14803 / 25,
    cert := { m := 1184, r := 6 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 19 / 1000, 113 / 4000, 153 / 4000, 197 / 4000],
        ds := [3239 / 10000000, 5599 / 5000000, 437 / 250000, 26597 / 10000000, 1203 / 312500],
        B' := 51573 / 100,
        cert := { m := 1031, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (61 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (27 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (218 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (53 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 7), .pdd (11) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (149 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (189 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (23) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (271 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i1_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_4 chain_17_P_i1_r11 = true := by
  decide +kernel

def caps_17_w2_1_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (151, 4000), (49, 1000), (243, 4000), (147, 2000), (7, 80), (103, 1000), (481, 4000), (559, 4000), (13, 80), (759, 4000), (897, 4000), (217, 800), (0, 1)]
def caps_17_w2_1 : List ℚ := ratCapsToList caps_17_w2_1_pairs
theorem caps_17_w2_1_ok : checkRatCapsNatDyadic 17 2048 2 1 caps_17_w2_1_pairs = true := by
  decide +kernel

def chain_17_P_i2_r4 : WIntervalChainRat := {
  r := 4,
  X := 29246800 / 57313,
  Dcell := 253,
  W_lo := 7 / 4,
  W_hi := 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126, 1 / 9],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000, 377891 / 20000000],
    B' := 33347 / 50,
    cert := { m := 1333, r := 22 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 6829200000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 80, 23 / 1000, 31 / 1000, 83 / 2000, 1 / 20, 123 / 2000, 77 / 1000, 157 / 2000, 37 / 400, 1 / 9],
        ds := [4271 / 100000000, 1877 / 12500000, 8641 / 20000000, 123347 / 100000000, 164463 / 100000000, 43857 / 20000000, 14619 / 5000000, 389841 / 100000000, 129947 / 25000000, 693051 / 100000000, 14961 / 1562500, 75781 / 5000000],
        B' := 12831 / 20,
        cert := { m := 1283, r := 1 / 10, t := 2 }
      },
      closures := [
        ((3, 13), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (227 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (89 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (67 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (91 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (547 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (53 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (491 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (403 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (499 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (231 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (89 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (157 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (88 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (569 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 344470000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 9 / 500, 31 / 1000, 39 / 1000, 13 / 250, 123 / 2000, 157 / 2000, 167 / 2000, 51 / 500, 51 / 500, 237 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 107089 / 100000000, 14847 / 10000000, 197961 / 100000000, 65987 / 25000000, 351931 / 100000000, 234621 / 50000000, 625657 / 100000000, 83421 / 10000000, 27807 / 2500000, 1483041 / 100000000],
        B' := 62007 / 100,
        cert := { m := 1240, r := 7 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (119 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (74 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (201 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (539 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (551 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (763 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (129 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (121 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (793 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (44 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (191 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (213 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (491 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (37 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (619 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (143 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (269 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (202 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 27516000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 151 / 4000, 49 / 1000, 243 / 4000, 147 / 2000, 7 / 80, 51 / 500, 29 / 250, 137 / 1000, 137 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 148357 / 100000000, 19781 / 10000000, 263747 / 100000000, 351663 / 100000000, 93777 / 20000000, 31259 / 5000000, 416787 / 50000000, 1111433 / 100000000, 1481911 / 100000000, 987941 / 50000000],
        B' := 117567 / 200,
        cert := { m := 1175, r := 67 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (143 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (7 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (48 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (249 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (63 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (401 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (51 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (151 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (413 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (107 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (169 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (127 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (417 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (154 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (843 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (109 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (253 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (122 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (801 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (81 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (183 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (114 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (879 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (72 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (213 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (319 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (397 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (153 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (126 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (111 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (69 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (133 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (201 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (777 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (193 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (511 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (99 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 620260000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 49 / 1000, 243 / 4000, 147 / 2000, 7 / 80, 103 / 1000, 481 / 4000, 559 / 4000, 13 / 80],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 25077 / 10000000, 741 / 200000, 49401 / 10000000, 16467 / 2500000, 3513 / 400000, 117101 / 10000000, 31227 / 2000000, 208181 / 10000000, 11103 / 400000],
        B' := 27317 / 50,
        cert := { m := 1092, r := 17 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (109 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (39 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (62 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (399 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((9, 4), .pdd (67 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (59 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (101 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (372 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (999 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (213 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (467 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (399 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (118) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 3), .pdd (347 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (156 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (687 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (117) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 3), .pdd (931 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (419 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (461 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 4704100000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 49 / 1000, 243 / 4000, 147 / 2000, 7 / 80, 103 / 1000, 481 / 4000, 559 / 4000, 13 / 80],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 25077 / 10000000, 741 / 200000, 49401 / 10000000, 16467 / 2500000, 3513 / 400000, 117101 / 10000000, 31227 / 2000000, 208181 / 10000000, 11103 / 400000],
        B' := 26777 / 50,
        cert := { m := 1071, r := 2 / 25, t := 2 }
      },
      closures := [
        ((1, 14), .pdd (111 / 100) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((1, 15), .pdd (123 / 100) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i2_r4_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w2_1 chain_17_P_i2_r4 = true := by
  decide +kernel

def chain_17_P_i2_r5 : WIntervalChainRat := {
  r := 5,
  X := 6206275 / 479,
  Dcell := 4295,
  W_lo := 7 / 4,
  W_hi := 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 132139 / 200,
    cert := { m := 1321, r := 39 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 2190500000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 17 / 500, 19 / 400, 113 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 169653 / 10000000],
        B' := 62507 / 100,
        cert := { m := 1250, r := 7 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (267 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (29 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (187 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (293 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (429 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (1167 / 1000) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (21 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (529 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (127 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (229 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (184 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (76 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (323 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (58 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (957 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (497 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (27 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (69 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (138 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 33134000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 47 / 2000, 3 / 80, 49 / 1000, 243 / 4000, 147 / 2000, 43 / 500, 51 / 500, 51 / 500, 53 / 400],
        ds := [4271 / 100000000, 44123 / 100000000, 38129 / 25000000, 40671 / 20000000, 13557 / 5000000, 4519 / 1250000, 482027 / 100000000, 642703 / 100000000, 428469 / 50000000, 142823 / 12500000, 2860613 / 100000000],
        B' := 1149 / 2,
        cert := { m := 1149, r := 0, t := 1 }
      },
      closures := [
        ((2, 14), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (3) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (81 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (49 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (343 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (481 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (639 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (331 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (501 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (7) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (981 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (37 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (187 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (127 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (961 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (67 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (351 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (707 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (12) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (91 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (11 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (291 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (117 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (199 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (6) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (159 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (32) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (287 / 200) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (609 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (161 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 86397000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 151 / 4000, 49 / 1000, 243 / 4000, 147 / 2000, 7 / 80, 103 / 1000, 481 / 4000, 559 / 4000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 25077 / 10000000, 18591 / 5000000, 6197 / 1250000, 33051 / 5000000, 88137 / 10000000, 29379 / 2500000, 156689 / 10000000, 208919 / 10000000],
        B' := 53537 / 100,
        cert := { m := 1070, r := 37 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (13 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (121 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (98 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (117 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (136 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (817 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (469 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (56 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((8, 5), .pdd (87 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (319 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (422 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (105) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (124) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 4), .pdd (42) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (147 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (108) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (143) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (177) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (332 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (116) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (171) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (226) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 3), .pdd (317 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (488 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (171) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (251) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i2_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w2_1 chain_17_P_i2_r5 = true := by
  decide +kernel

def chain_17_P_i2_r6 : WIntervalChainRat := {
  r := 6,
  X := 124108160 / 501,
  Dcell := 64416,
  W_lo := 7 / 4,
  W_hi := 2,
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
        Rs := [1 / 306, 3 / 400, 7 / 400, 57 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 3 / 40, 157 / 2000, 97 / 1000],
        ds := [4271 / 100000000, 9113 / 50000000, 9999 / 10000000, 33807 / 20000000, 225381 / 100000000, 75127 / 25000000, 200339 / 50000000, 267119 / 50000000, 356159 / 50000000, 129857 / 10000000],
        B' := 117763 / 200,
        cert := { m := 1177, r := 63 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (3 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (171 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (161 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (38 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (247 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (26 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (9 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (163 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (159 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (173 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (154 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (309 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (111 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (81 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (799 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (79 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (231 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (57 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 365090000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 49 / 1000, 243 / 4000, 147 / 2000, 7 / 80, 103 / 1000, 481 / 4000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 25077 / 10000000, 301 / 80000, 50167 / 10000000, 6689 / 1000000, 89187 / 10000000, 118917 / 10000000, 39639 / 2500000],
        B' := 2139 / 4,
        cert := { m := 1069, r := 1 / 2, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (147 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (43 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (199 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (63 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (313 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (377 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (221 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (233 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (151 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (749 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (901 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (184 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (13) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (161 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (11) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (15) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (102 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (53 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (164 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (139 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (211 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (144 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (196 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (254 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (71 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (251 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (38) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (519 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (353 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 4), .pdd (52 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (24) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (212 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (641 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (439 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (82 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (38) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (671 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (101) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i2_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w2_1 chain_17_P_i2_r6 = true := by
  decide +kernel

def chain_17_P_i2_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 7 / 4,
  W_hi := 2,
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
        Rs := [1 / 306, 21 / 2000, 9 / 400, 67 / 2000, 49 / 1000, 243 / 4000, 7 / 100, 157 / 2000, 99 / 1000],
        ds := [4271 / 100000000, 2489 / 6250000, 9899 / 6250000, 29327 / 12500000, 156411 / 50000000, 52137 / 12500000, 556129 / 100000000, 370753 / 50000000, 727677 / 50000000],
        B' := 109291 / 200,
        cert := { m := 1092, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (27 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (149 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (48 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (119 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (117 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (177 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (249 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (333 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (427 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (127 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (321 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (113 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (151 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (27 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (259 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (108 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (131 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (923 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (63 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (73 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (28 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (187 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (71 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (158 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (121 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (203 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (131 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (77 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (223 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (171 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 1952400000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 49 / 1000, 243 / 4000, 147 / 2000, 7 / 80, 103 / 1000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 25077 / 10000000, 19047 / 5000000, 50793 / 10000000, 2709 / 400000, 90301 / 10000000, 60201 / 5000000],
        B' := 12833 / 25,
        cert := { m := 1026, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (131 / 100) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (149 / 50) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((2, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (293 / 50) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((3, 11), .pdd (169 / 25) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((3, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (59 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 10), .pdd (14) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 11), .pdd (81 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((7, 6), .pdd (437 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 7), .pdd (306 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 8), .pdd (401 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 9), .pdd (496 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 10), .pdd (118) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 5), .pdd (537 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 6), .pdd (394 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 7), .pdd (110) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 8), .pdd (145) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 9), .pdd (179) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 4), .pdd (50) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 5), .pdd (907 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 6), .pdd (133) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 7), .pdd (186) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 8), .pdd (244) { m := 1092, r := 0, t := 1 } 547 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i2_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w2_1 chain_17_P_i2_r7 = true := by
  decide +kernel

def chain_17_P_i2_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 7 / 4,
  W_hi := 2,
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
        Rs := [1 / 306, 3 / 200, 113 / 4000, 151 / 4000, 49 / 1000, 243 / 4000, 147 / 2000, 7 / 80],
        ds := [4271 / 100000000, 85719 / 100000000, 25713 / 12500000, 8571 / 3125000, 384513 / 100000000, 102537 / 20000000, 683581 / 100000000, 455721 / 50000000],
        B' := 20957 / 40,
        cert := { m := 1047, r := 17 / 20, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 10), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (241 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (137 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (73 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (467 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (271 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (104 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (147 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (157 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (321 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (553 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (212 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (12) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (16) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (3) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (123 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (53 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (163 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (23) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (541 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (111 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (191 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (147 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i2_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w2_1 chain_17_P_i2_r8 = true := by
  decide +kernel

def chain_17_P_i2_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 7 / 4,
  W_hi := 2,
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
        Rs := [1 / 200, 19 / 1000, 113 / 4000, 151 / 4000, 49 / 1000, 243 / 4000, 147 / 2000],
        ds := [999 / 10000000, 13251 / 10000000, 4417 / 2500000, 25077 / 10000000, 9673 / 2500000, 5159 / 1000000, 68787 / 10000000],
        B' := 12531 / 25,
        cert := { m := 1002, r := 12 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (27 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (159 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (37 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (19 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (129 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (663 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (204 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (487 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (817 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (111 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (71 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (35 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (113 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (167 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (113 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (29) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (179 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (131 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (217 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (32) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (217 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (557 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i2_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w2_1 chain_17_P_i2_r9 = true := by
  decide +kernel

def chain_17_P_i2_r10 : WIntervalChainRat := {
  r := 10,
  X := 119000750978825 / 258,
  Dcell := 16470692177,
  W_lo := 7 / 4,
  W_hi := 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 14479 / 25,
    cert := { m := 1158, r := 8 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 49 / 1000, 243 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 25077 / 10000000, 2427 / 625000, 51777 / 10000000],
        B' := 9811 / 20,
        cert := { m := 981, r := 1 / 10, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (73 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (153 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (339 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (152 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (697 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (196 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (62 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (73 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (167 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (109 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (133 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (156 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (179 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (174 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (223 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (271 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (319 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (731 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i2_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w2_1 chain_17_P_i2_r10 = true := by
  decide +kernel

def chain_17_P_i2_r11 : WIntervalChainRat := {
  r := 11,
  X := 1980915606581187400 / 1331,
  Dcell := 34271896307633,
  W_lo := 7 / 4,
  W_hi := 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 118217 / 200,
    cert := { m := 1182, r := 17 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 19 / 1000, 113 / 4000, 151 / 4000, 49 / 1000],
        ds := [3239 / 10000000, 5599 / 5000000, 437 / 250000, 25077 / 10000000, 39033 / 10000000],
        B' := 20603 / 40,
        cert := { m := 1030, r := 3 / 20, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (61 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (27 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (222 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (54 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (127 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (15) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (191 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (116 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (273 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i2_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w2_1 chain_17_P_i2_r11 = true := by
  decide +kernel

def caps_17_w9_4_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (151, 4000), (97, 2000), (241, 4000), (291, 4000), (347, 4000), (51, 500), (119, 1000), (553, 4000), (643, 4000), (47, 250), (889, 4000), (43, 160), (0, 1)]
def caps_17_w9_4 : List ℚ := ratCapsToList caps_17_w9_4_pairs
theorem caps_17_w9_4_ok : checkRatCapsNatDyadic 17 2048 9 4 caps_17_w9_4_pairs = true := by
  decide +kernel

def chain_17_P_i3_r4 : WIntervalChainRat := {
  r := 4,
  X := 14623400 / 33183,
  Dcell := 253,
  W_lo := 2,
  W_hi := 9 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126, 1 / 9],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000, 377891 / 20000000],
    B' := 133139 / 200,
    cert := { m := 1331, r := 39 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 6829200000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 80, 23 / 1000, 31 / 1000, 83 / 2000, 1 / 20, 123 / 2000, 77 / 1000, 157 / 2000, 37 / 400, 1 / 9],
        ds := [4271 / 100000000, 1877 / 12500000, 8641 / 20000000, 123347 / 100000000, 164463 / 100000000, 43857 / 20000000, 14619 / 5000000, 389841 / 100000000, 129947 / 25000000, 693051 / 100000000, 14961 / 1562500, 75781 / 5000000],
        B' := 128061 / 200,
        cert := { m := 1280, r := 61 / 100, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (227 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (89 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (67 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (91 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (547 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (53 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (491 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (403 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (499 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (231 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (89 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (157 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (88 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (569 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 344470000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 9 / 500, 31 / 1000, 39 / 1000, 13 / 250, 123 / 2000, 157 / 2000, 167 / 2000, 51 / 500, 51 / 500, 237 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 107089 / 100000000, 14847 / 10000000, 197961 / 100000000, 65987 / 25000000, 351931 / 100000000, 234621 / 50000000, 625657 / 100000000, 83421 / 10000000, 27807 / 2500000, 1483041 / 100000000],
        B' := 30941 / 50,
        cert := { m := 1237, r := 16 / 25, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (119 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (74 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (201 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (539 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (551 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (763 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (129 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (121 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (793 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (44 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (191 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (213 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (491 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (37 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (619 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (143 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (269 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (202 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 27516000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 151 / 4000, 97 / 2000, 241 / 4000, 291 / 4000, 347 / 4000, 51 / 500, 29 / 250, 137 / 1000, 137 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 148357 / 100000000, 19781 / 10000000, 263747 / 100000000, 351663 / 100000000, 93777 / 20000000, 31259 / 5000000, 416787 / 50000000, 1111433 / 100000000, 1481911 / 100000000, 987941 / 50000000],
        B' := 117317 / 200,
        cert := { m := 1173, r := 17 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (143 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (7 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (48 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (249 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (63 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (401 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (52 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (307 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (21 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (136 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (172 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (129 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (17 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (627 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (857 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (111 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (259 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (821 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (121 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (83 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (47 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (467 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (9) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (74 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (109 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (319 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (397 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (153 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (126 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (111 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (69 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (133 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (201 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (777 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (193 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (511 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (99 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 620260000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 97 / 2000, 241 / 4000, 291 / 4000, 347 / 4000, 51 / 500, 119 / 1000, 553 / 4000, 643 / 4000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 25077 / 10000000, 36211 / 10000000, 24141 / 5000000, 64377 / 10000000, 85837 / 10000000, 2289 / 200000, 763 / 50000, 203467 / 10000000, 27129 / 1000000],
        B' := 10933 / 20,
        cert := { m := 1093, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (109 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (39 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (62 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (399 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((10, 4), .pdd (22) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (97 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (414 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (122) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 3), .pdd (723 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (163 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (358 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (122) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 3), .pdd (487 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (439 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (193 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 5649900000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 97 / 2000, 241 / 4000, 291 / 4000, 347 / 4000, 51 / 500, 119 / 1000, 553 / 4000, 643 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 25077 / 10000000, 36211 / 10000000, 24141 / 5000000, 64377 / 10000000, 85837 / 10000000, 2289 / 200000, 763 / 50000, 203467 / 10000000, 27129 / 1000000],
        B' := 10717 / 20,
        cert := { m := 1071, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (109 / 100) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((1, 15), .pdd (121 / 100) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i3_r4_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_4 chain_17_P_i3_r4 = true := by
  decide +kernel

def chain_17_P_i3_r5 : WIntervalChainRat := {
  r := 5,
  X := 496502000 / 42809,
  Dcell := 4295,
  W_lo := 2,
  W_hi := 9 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 131951 / 200,
    cert := { m := 1319, r := 51 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 2190500000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 17 / 500, 19 / 400, 113 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 169653 / 10000000],
        B' := 62413 / 100,
        cert := { m := 1248, r := 13 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (267 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (29 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (187 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (293 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (429 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (1167 / 1000) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (21 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (529 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (127 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (229 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (184 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (76 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (323 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (58 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (957 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (497 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (27 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (69 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (138 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 33134000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 47 / 2000, 3 / 80, 97 / 2000, 241 / 4000, 291 / 4000, 43 / 500, 51 / 500, 51 / 500, 53 / 400],
        ds := [4271 / 100000000, 44123 / 100000000, 38129 / 25000000, 40671 / 20000000, 13557 / 5000000, 4519 / 1250000, 482027 / 100000000, 642703 / 100000000, 428469 / 50000000, 142823 / 12500000, 2860613 / 100000000],
        B' := 14339 / 25,
        cert := { m := 1147, r := 3 / 25, t := 2 }
      },
      closures := [
        ((2, 14), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (3) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (33 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (5 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (349 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (489 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (651 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (99 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (51 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (713 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (499 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (19 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (383 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (651 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (493 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (69 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (351 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (707 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (12) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (91 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (11 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (291 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (117 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (199 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (6) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (159 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (32) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (287 / 200) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (609 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (161 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 86397000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 151 / 4000, 97 / 2000, 241 / 4000, 291 / 4000, 347 / 4000, 51 / 500, 119 / 1000, 553 / 4000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 25077 / 10000000, 18163 / 5000000, 9687 / 2000000, 3229 / 500000, 86107 / 10000000, 11481 / 1000000, 3827 / 250000, 204107 / 10000000],
        B' := 107163 / 200,
        cert := { m := 1071, r := 63 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (13 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (121 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (98 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (117 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (136 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (817 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (469 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (56 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((8, 5), .pdd (223 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (327 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (173 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (107) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (127) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (689 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (121) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (177) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (234) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 3), .pdd (33) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (102) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (178) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (261) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i3_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_4 chain_17_P_i3_r5 = true := by
  decide +kernel

def chain_17_P_i3_r6 : WIntervalChainRat := {
  r := 6,
  X := 124108160 / 501,
  Dcell := 64416,
  W_lo := 2,
  W_hi := 9 / 4,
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
        Rs := [1 / 306, 3 / 400, 7 / 400, 57 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 3 / 40, 157 / 2000, 97 / 1000],
        ds := [4271 / 100000000, 9113 / 50000000, 9999 / 10000000, 33807 / 20000000, 225381 / 100000000, 75127 / 25000000, 200339 / 50000000, 267119 / 50000000, 356159 / 50000000, 129857 / 10000000],
        B' := 117763 / 200,
        cert := { m := 1177, r := 63 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (3 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (171 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (161 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (38 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (247 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (26 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (9 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (163 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (159 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (173 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (154 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (309 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (111 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (81 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (799 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (79 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (231 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (57 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 365090000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 97 / 2000, 241 / 4000, 291 / 4000, 347 / 4000, 51 / 500, 119 / 1000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 25077 / 10000000, 18381 / 5000000, 6127 / 1250000, 13071 / 2000000, 87141 / 10000000, 29047 / 2500000, 77459 / 5000000],
        B' := 107187 / 200,
        cert := { m := 1071, r := 87 / 100, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (147 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (43 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (199 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (63 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (313 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (377 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (221 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (233 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (151 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (749 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (901 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (749 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (51 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (66 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (82 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (56 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (153 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (104 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (269 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (167 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (143 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (108 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (148 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (201 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (521 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (73 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (257 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (389 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (266 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (723 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (124 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (219 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (661 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (181 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (17) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (197 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (348 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (105) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i3_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_4 chain_17_P_i3_r6 = true := by
  decide +kernel

def chain_17_P_i3_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 2,
  W_hi := 9 / 4,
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
        Rs := [1 / 306, 21 / 2000, 9 / 400, 67 / 2000, 97 / 2000, 241 / 4000, 7 / 100, 157 / 2000, 99 / 1000],
        ds := [4271 / 100000000, 2489 / 6250000, 9899 / 6250000, 29327 / 12500000, 156411 / 50000000, 52137 / 12500000, 556129 / 100000000, 370753 / 50000000, 727677 / 50000000],
        B' := 109291 / 200,
        cert := { m := 1092, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (27 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (149 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (48 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (119 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (117 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (177 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (249 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (333 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (427 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (129 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (54 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (327 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (23 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (123 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (137 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (263 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (22 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (333 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (939 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (63 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (73 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (28 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (187 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (71 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (158 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (121 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (203 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (131 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (77 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (223 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (171 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 1952400000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 97 / 2000, 241 / 4000, 291 / 4000, 347 / 4000, 51 / 500],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 25077 / 10000000, 37083 / 10000000, 12421 / 2500000, 33123 / 5000000, 88329 / 10000000, 117773 / 10000000],
        B' := 5143 / 10,
        cert := { m := 1028, r := 3 / 5, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (131 / 100) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (149 / 50) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((2, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (293 / 50) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((3, 11), .pdd (169 / 25) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((3, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (59 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 10), .pdd (14) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 11), .pdd (81 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((7, 6), .pdd (224 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 7), .pdd (314 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 8), .pdd (823 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 9), .pdd (102) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 10), .pdd (121) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 5), .pdd (55) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 6), .pdd (807 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 7), .pdd (113) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 8), .pdd (148) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 9), .pdd (183) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 5), .pdd (187 / 2) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 6), .pdd (137) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 7), .pdd (192) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 8), .pdd (252) { m := 1092, r := 0, t := 1 } 547 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i3_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_4 chain_17_P_i3_r7 = true := by
  decide +kernel

def chain_17_P_i3_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 2,
  W_hi := 9 / 4,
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
        Rs := [1 / 306, 3 / 200, 113 / 4000, 151 / 4000, 97 / 2000, 241 / 4000, 291 / 4000, 347 / 4000],
        ds := [4271 / 100000000, 85719 / 100000000, 25713 / 12500000, 8571 / 3125000, 370837 / 100000000, 251649 / 50000000, 83883 / 12500000, 894753 / 100000000],
        B' := 104941 / 200,
        cert := { m := 1049, r := 41 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 10), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (241 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (137 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (73 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (467 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (69 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (423 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (599 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (799 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (51 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (163 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (281 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (863 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (61 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (163 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (77 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (631 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (109 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (167 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (118 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (41 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (277 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (57 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (98 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (301 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i3_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_4 chain_17_P_i3_r8 = true := by
  decide +kernel

def chain_17_P_i3_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 2,
  W_hi := 9 / 4,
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
        Rs := [1 / 200, 19 / 1000, 113 / 4000, 151 / 4000, 97 / 2000, 241 / 4000, 291 / 4000],
        ds := [999 / 10000000, 13251 / 10000000, 4417 / 2500000, 25077 / 10000000, 37083 / 10000000, 63 / 12500, 21 / 3125],
        B' := 502,
        cert := { m := 1004, r := 0, t := 1 }
      },
      closures := [
        ((1, 15), .pdd (27 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (159 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (37 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (19 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (129 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (663 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (204 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (487 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (208 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (113 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (29 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (89 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (23 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (17) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (23) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (148 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (182 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (67 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (223 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (164 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (223 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (286 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i3_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_4 chain_17_P_i3_r9 = true := by
  decide +kernel

def chain_17_P_i3_r10 : WIntervalChainRat := {
  r := 10,
  X := 95200600783060 / 239,
  Dcell := 16470692177,
  W_lo := 2,
  W_hi := 9 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 115583 / 200,
    cert := { m := 1155, r := 83 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 151 / 4000, 97 / 2000, 241 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 25077 / 10000000, 37083 / 10000000, 51107 / 10000000],
        B' := 48981 / 100,
        cert := { m := 979, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (73 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (153 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (339 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (152 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (697 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (196 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (62 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (73 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (167 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (111 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (271 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (159 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (73 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (177 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (453 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (276 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (649 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (372 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i3_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_4 chain_17_P_i3_r10 = true := by
  decide +kernel

def chain_17_P_i3_r11 : WIntervalChainRat := {
  r := 11,
  X := 3961831213162374800 / 3083,
  Dcell := 34271896307633,
  W_lo := 2,
  W_hi := 9 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 117967 / 200,
    cert := { m := 1179, r := 67 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 19 / 1000, 113 / 4000, 151 / 4000, 97 / 2000],
        ds := [3239 / 10000000, 5599 / 5000000, 437 / 250000, 25077 / 10000000, 37083 / 10000000],
        B' := 102853 / 200,
        cert := { m := 1028, r := 53 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (61 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (27 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (222 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (54 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (127 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (153 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (97 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (118 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (139 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i3_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_4 chain_17_P_i3_r11 = true := by
  decide +kernel

def caps_17_w5_2_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (3, 80), (6, 125), (239, 4000), (289, 4000), (43, 500), (101, 1000), (59, 500), (137, 1000), (319, 2000), (149, 800), (881, 4000), (1067, 4000), (0, 1)]
def caps_17_w5_2 : List ℚ := ratCapsToList caps_17_w5_2_pairs
theorem caps_17_w5_2_ok : checkRatCapsNatDyadic 17 2048 5 2 caps_17_w5_2_pairs = true := by
  decide +kernel

def chain_17_P_i4_r4 : WIntervalChainRat := {
  r := 4,
  X := 430100 / 1113,
  Dcell := 253,
  W_lo := 9 / 4,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126, 1 / 9],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000, 377891 / 20000000],
    B' := 26583 / 40,
    cert := { m := 1329, r := 3 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 6829200000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 80, 23 / 1000, 31 / 1000, 83 / 2000, 1 / 20, 123 / 2000, 77 / 1000, 157 / 2000, 37 / 400, 1 / 9],
        ds := [4271 / 100000000, 1877 / 12500000, 8641 / 20000000, 123347 / 100000000, 164463 / 100000000, 43857 / 20000000, 14619 / 5000000, 389841 / 100000000, 129947 / 25000000, 693051 / 100000000, 14961 / 1562500, 75781 / 5000000],
        B' := 127837 / 200,
        cert := { m := 1278, r := 37 / 100, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (227 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (89 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (67 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (91 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (547 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (53 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (491 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (403 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (499 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (231 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (89 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (157 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (88 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (569 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 344470000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 9 / 500, 31 / 1000, 39 / 1000, 13 / 250, 123 / 2000, 157 / 2000, 167 / 2000, 51 / 500, 51 / 500, 237 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 107089 / 100000000, 14847 / 10000000, 197961 / 100000000, 65987 / 25000000, 351931 / 100000000, 234621 / 50000000, 625657 / 100000000, 83421 / 10000000, 27807 / 2500000, 1483041 / 100000000],
        B' := 123541 / 200,
        cert := { m := 1235, r := 41 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (119 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (74 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (201 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (539 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (551 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (763 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (129 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (121 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (793 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (44 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (191 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (213 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (491 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (37 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (619 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (143 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (269 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (202 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 27516000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000, 29 / 250, 137 / 1000, 137 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 148357 / 100000000, 19781 / 10000000, 263747 / 100000000, 351663 / 100000000, 93777 / 20000000, 31259 / 5000000, 416787 / 50000000, 1111433 / 100000000, 1481911 / 100000000, 987941 / 50000000],
        B' := 58547 / 100,
        cert := { m := 1170, r := 47 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (143 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (71 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (251 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (159 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (101 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (313 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (107 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (277 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (701 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (263 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (108 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (319 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (218 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (113 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (66 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (127 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (167 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (123 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (169 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (48 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (239 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (461 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (76 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (112 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (329 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (819 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (79 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (259 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (111 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (69 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (133 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (201 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (777 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (193 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (511 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (99 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 620260000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000, 59 / 500, 137 / 1000, 319 / 2000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 17823 / 5000000, 47529 / 10000000, 15843 / 2500000, 5281 / 625000, 56331 / 5000000, 18777 / 1250000, 6259 / 312500, 267051 / 10000000],
        B' := 27343 / 50,
        cert := { m := 1093, r := 18 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (109 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (39 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (62 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (399 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((10, 4), .pdd (227 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (499 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (853 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (126) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 3), .pdd (101 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (453 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (997 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 6606100000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000, 59 / 500, 137 / 1000, 319 / 2000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 17823 / 5000000, 47529 / 10000000, 15843 / 2500000, 5281 / 625000, 56331 / 5000000, 18777 / 1250000, 6259 / 312500, 267051 / 10000000],
        B' := 26803 / 50,
        cert := { m := 1072, r := 3 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (107 / 100) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((1, 15), .pdd (119 / 100) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i4_r4_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w5_2 chain_17_P_i4_r4 = true := by
  decide +kernel

def chain_17_P_i4_r5 : WIntervalChainRat := {
  r := 5,
  X := 496502000 / 48819,
  Dcell := 4295,
  W_lo := 9 / 4,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 16466 / 25,
    cert := { m := 1317, r := 7 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 2190500000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 17 / 500, 19 / 400, 113 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 169653 / 10000000],
        B' := 62301 / 100,
        cert := { m := 1246, r := 1 / 50, t := 2 }
      },
      closures := [
        ((3, 13), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (267 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (29 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (187 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (293 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (429 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (1167 / 1000) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (21 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (529 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (127 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (229 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (184 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (76 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (323 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (58 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (957 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (497 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (27 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (69 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (138 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 33134000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 47 / 2000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000, 51 / 500, 53 / 400],
        ds := [4271 / 100000000, 44123 / 100000000, 38129 / 25000000, 40671 / 20000000, 13557 / 5000000, 4519 / 1250000, 482027 / 100000000, 642703 / 100000000, 428469 / 50000000, 142823 / 12500000, 2860613 / 100000000],
        B' := 14311 / 25,
        cert := { m := 1144, r := 22 / 25, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (3) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (42 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (127 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (89 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (249 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (663 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (101 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (171 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (519 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (29 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (51 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (39 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (331 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (14) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (351 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (707 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (12) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (91 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (227 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (6) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (121 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (103 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (6) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (159 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (32) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (287 / 200) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (609 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (161 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 86397000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000, 59 / 500, 137 / 1000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 973 / 400000, 17829 / 5000000, 5943 / 1250000, 1981 / 312500, 84523 / 10000000, 56349 / 5000000, 30053 / 2000000, 100177 / 5000000],
        B' := 26803 / 50,
        cert := { m := 1072, r := 3 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (13 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (121 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (98 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (117 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (136 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((10, 4), .pdd (709 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (124) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (182) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (241) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (105) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (185) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (271) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i4_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w5_2 chain_17_P_i4_r5 = true := by
  decide +kernel

def chain_17_P_i4_r6 : WIntervalChainRat := {
  r := 6,
  X := 744648960 / 3149,
  Dcell := 64416,
  W_lo := 9 / 4,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000],
    B' := 129439 / 200,
    cert := { m := 1294, r := 39 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 367790000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 7 / 400, 57 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 3 / 40, 157 / 2000, 97 / 1000],
        ds := [4271 / 100000000, 9113 / 50000000, 9999 / 10000000, 33807 / 20000000, 225381 / 100000000, 75127 / 25000000, 200339 / 50000000, 267119 / 50000000, 356159 / 50000000, 129857 / 10000000],
        B' := 29421 / 50,
        cert := { m := 1176, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (3 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (171 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (161 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (38 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (247 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (26 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (9 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (163 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (159 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (173 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (154 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (309 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (111 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (81 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (799 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (79 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (231 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (57 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 365090000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000, 59 / 500],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 17953 / 5000000, 241 / 50000, 64267 / 10000000, 8569 / 1000000, 57127 / 5000000, 152339 / 10000000],
        B' := 53671 / 100,
        cert := { m := 1073, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (147 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (43 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (199 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (63 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (313 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (377 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (221 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (47 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (609 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (189 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (909 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (763 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (52 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (67 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (167 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (57 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (31 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (211 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (137 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (34) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (29 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (22) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (301 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (204 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (53) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (149 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (132 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (199 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (109 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (741 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (51 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (451 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (341 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (467 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (35 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (203 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (717 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (108) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 832630000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000, 59 / 500],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 17953 / 5000000, 241 / 50000, 64267 / 10000000, 8569 / 1000000, 57127 / 5000000, 152339 / 10000000],
        B' := 52591 / 100,
        cert := { m := 1051, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (153 / 200) { m := 1073, r := 0, t := 1 } 537 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i4_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w5_2 chain_17_P_i4_r6 = true := by
  decide +kernel

def chain_17_P_i4_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 9 / 4,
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
        Rs := [1 / 306, 21 / 2000, 9 / 400, 67 / 2000, 6 / 125, 239 / 4000, 7 / 100, 157 / 2000, 99 / 1000],
        ds := [4271 / 100000000, 2489 / 6250000, 9899 / 6250000, 29327 / 12500000, 156411 / 50000000, 52137 / 12500000, 556129 / 100000000, 370753 / 50000000, 727677 / 50000000],
        B' := 109291 / 200,
        cert := { m := 1092, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (27 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (149 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (48 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (119 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (117 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (177 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (249 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (333 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (427 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (11 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (333 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (469 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (627 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (7 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (67 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (112 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (339 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (239 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (63 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (73 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (28 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (187 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (71 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (158 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (121 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (203 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (131 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (77 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (223 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (171 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 1952400000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500, 101 / 1000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 17953 / 5000000, 4873 / 1000000, 32487 / 5000000, 10829 / 1250000, 11551 / 1000000],
        B' := 51549 / 100,
        cert := { m := 1030, r := 49 / 50, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (131 / 100) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (149 / 50) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((2, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (293 / 50) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((3, 11), .pdd (169 / 25) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((3, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (119 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 10), .pdd (141 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 11), .pdd (163 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((7, 6), .pdd (228 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 7), .pdd (639 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 8), .pdd (837 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 9), .pdd (103) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 10), .pdd (123) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 5), .pdd (563 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 6), .pdd (827 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 7), .pdd (116) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 8), .pdd (152) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 9), .pdd (188) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 5), .pdd (193 / 2) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 6), .pdd (142) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 7), .pdd (198) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 8), .pdd (260) { m := 1092, r := 0, t := 1 } 547 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i4_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w5_2 chain_17_P_i4_r7 = true := by
  decide +kernel

def chain_17_P_i4_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 9 / 4,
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
        Rs := [1 / 306, 3 / 200, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000, 43 / 500],
        ds := [4271 / 100000000, 85719 / 100000000, 10113 / 5000000, 3371 / 1250000, 179787 / 50000000, 495387 / 100000000, 660517 / 100000000, 88069 / 10000000],
        B' := 26283 / 50,
        cert := { m := 1051, r := 8 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 10), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (241 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (369 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (471 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (281 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (431 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (61 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (407 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (52 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (83 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (143 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (879 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (62 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (83 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (313 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (321 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (111 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (17) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (24) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (21 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (142 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (58 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (201 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (154 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i4_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w5_2 chain_17_P_i4_r8 = true := by
  decide +kernel

def chain_17_P_i4_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 9 / 4,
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
        Rs := [1 / 200, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000, 289 / 4000],
        ds := [999 / 10000000, 13251 / 10000000, 4417 / 2500000, 973 / 400000, 17953 / 5000000, 781 / 156250, 33323 / 5000000],
        B' := 50267 / 100,
        cert := { m := 1005, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (27 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (159 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (37 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (19 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (521 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (669 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (823 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (983 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (847 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (23 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (74 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (91 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (117 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (173 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (117 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (301 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (37) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (68 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (227 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (167 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (453 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (581 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i4_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w5_2 chain_17_P_i4_r9 = true := by
  decide +kernel

def chain_17_P_i4_r10 : WIntervalChainRat := {
  r := 10,
  X := 1904012015661200 / 5451,
  Dcell := 16470692177,
  W_lo := 9 / 4,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000],
    B' := 2884 / 5,
    cert := { m := 1153, r := 3 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 16106000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125, 239 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 17953 / 5000000, 50637 / 10000000],
        B' := 97861 / 200,
        cert := { m := 978, r := 61 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (73 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (153 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (339 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (152 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (697 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (196 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (147 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (84 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (113 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (138 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (162 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (371 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (361 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (461 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (281 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (66) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (757 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i4_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w5_2 chain_17_P_i4_r10 = true := by
  decide +kernel

def chain_17_P_i4_r11 : WIntervalChainRat := {
  r := 11,
  X := 990457803290593700 / 879,
  Dcell := 34271896307633,
  W_lo := 9 / 4,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000],
    B' := 14718 / 25,
    cert := { m := 1177, r := 11 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 42227000000000000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 19 / 1000, 113 / 4000, 3 / 80, 6 / 125],
        ds := [3239 / 10000000, 5599 / 5000000, 437 / 250000, 973 / 400000, 17953 / 5000000],
        B' := 12842 / 25,
        cert := { m := 1027, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (61 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (27 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (224 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (109 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (64 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (78 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (99 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (24) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (283 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i4_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w5_2 chain_17_P_i4_r11 = true := by
  decide +kernel

def caps_17_w11_4_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (3, 80), (191, 4000), (237, 4000), (287, 4000), (341, 4000), (401, 4000), (117, 1000), (17, 125), (633, 4000), (739, 4000), (7, 32), (53, 200), (0, 1)]
def caps_17_w11_4 : List ℚ := ratCapsToList caps_17_w11_4_pairs
theorem caps_17_w11_4_ok : checkRatCapsNatDyadic 17 2048 11 4 caps_17_w11_4_pairs = true := by
  decide +kernel

def chain_17_P_i5_r4 : WIntervalChainRat := {
  r := 4,
  X := 29246800 / 93209,
  Dcell := 253,
  W_lo := 5 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126, 1 / 9],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000, 377891 / 20000000],
    B' := 132561 / 200,
    cert := { m := 1325, r := 61 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 6829200000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 80, 23 / 1000, 31 / 1000, 83 / 2000, 1 / 20, 123 / 2000, 77 / 1000, 157 / 2000, 37 / 400, 1 / 9],
        ds := [4271 / 100000000, 1877 / 12500000, 8641 / 20000000, 123347 / 100000000, 164463 / 100000000, 43857 / 20000000, 14619 / 5000000, 389841 / 100000000, 129947 / 25000000, 693051 / 100000000, 14961 / 1562500, 75781 / 5000000],
        B' := 127483 / 200,
        cert := { m := 1274, r := 83 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (227 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (89 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (67 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (91 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (547 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (53 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (491 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (403 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (499 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (231 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (89 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (157 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (88 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (569 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 344470000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 9 / 500, 31 / 1000, 39 / 1000, 13 / 250, 123 / 2000, 157 / 2000, 167 / 2000, 51 / 500, 51 / 500, 237 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 107089 / 100000000, 14847 / 10000000, 197961 / 100000000, 65987 / 25000000, 351931 / 100000000, 234621 / 50000000, 625657 / 100000000, 83421 / 10000000, 27807 / 2500000, 1483041 / 100000000],
        B' := 123187 / 200,
        cert := { m := 1231, r := 87 / 100, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (119 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (74 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (201 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (539 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (551 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (763 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (129 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (121 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (793 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (44 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (191 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (213 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (491 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (37 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (619 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (143 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (269 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (202 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 27516000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000, 29 / 250, 17 / 125, 137 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 148357 / 100000000, 19781 / 10000000, 263747 / 100000000, 351663 / 100000000, 93777 / 20000000, 31259 / 5000000, 416787 / 50000000, 1111433 / 100000000, 1481911 / 100000000, 987941 / 50000000],
        B' := 5837 / 10,
        cert := { m := 1167, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (143 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (71 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (251 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (159 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (101 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (107 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (79 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (108 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (559 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (177 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (67 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (22 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (649 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (222 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (23 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (67 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (517 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (17 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (197 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (49 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (189 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (31 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (229 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (419 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (81 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (133 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (111 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (69 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (133 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (207 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (799 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (199 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (511 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (99 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 620260000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000, 117 / 1000, 17 / 125, 633 / 4000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 34949 / 10000000, 11687 / 2500000, 62331 / 10000000, 83109 / 10000000, 27703 / 2500000, 591 / 40000, 197001 / 10000000, 262669 / 10000000],
        B' := 109249 / 200,
        cert := { m := 1092, r := 49 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (109 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (39 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (62 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (399 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((10, 4), .pdd (117 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (257 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (879 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (130) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 3), .pdd (52 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (234 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (103) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 7565700000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000, 117 / 1000, 17 / 125, 633 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 34949 / 10000000, 11687 / 2500000, 62331 / 10000000, 83109 / 10000000, 27703 / 2500000, 591 / 40000, 197001 / 10000000, 262669 / 10000000],
        B' := 107089 / 200,
        cert := { m := 1070, r := 89 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (997 / 1000) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((1, 15), .pdd (111 / 100) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i5_r4_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w11_4 chain_17_P_i5_r4 = true := by
  decide +kernel

def chain_17_P_i5_r5 : WIntervalChainRat := {
  r := 5,
  X := 496502000 / 54977,
  Dcell := 4295,
  W_lo := 5 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 65763 / 100,
    cert := { m := 1315, r := 13 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 2190500000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 17 / 500, 19 / 400, 113 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 169653 / 10000000],
        B' := 622,
        cert := { m := 1244, r := 0, t := 1 }
      },
      closures := [
        ((3, 13), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (267 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (29 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (187 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (293 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (429 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (1167 / 1000) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (21 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (529 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (127 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (229 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (184 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (76 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (323 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (58 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (957 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (497 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (27 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (69 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (138 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 33134000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 47 / 2000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000, 51 / 500, 53 / 400],
        ds := [4271 / 100000000, 44123 / 100000000, 38129 / 25000000, 40671 / 20000000, 13557 / 5000000, 4519 / 1250000, 482027 / 100000000, 642703 / 100000000, 428469 / 50000000, 142823 / 12500000, 2860613 / 100000000],
        B' := 57143 / 100,
        cert := { m := 1142, r := 43 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (3) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (17 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (257 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (359 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (503 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (669 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (41 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (349 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (132 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (369 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (103 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (197 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (99 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (673 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (51 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (143 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (34 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (359 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (29 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (123 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (93 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (58 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (123 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (62 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (21) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (6) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (159 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (32) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (287 / 200) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (609 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (161 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 86397000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000, 117 / 1000, 17 / 125],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 973 / 400000, 34949 / 10000000, 46807 / 10000000, 6241 / 1000000, 41607 / 5000000, 13869 / 1250000, 4623 / 312500, 197249 / 10000000],
        B' := 107203 / 200,
        cert := { m := 1072, r := 3 / 100, t := 2 }
      },
      closures := [
        ((1, 15), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (13 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (121 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (98 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (117 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (136 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((10, 4), .pdd (731 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (128) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (188) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (248) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (108) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (190) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (278) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i5_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w11_4 chain_17_P_i5_r5 = true := by
  decide +kernel

def chain_17_P_i5_r6 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 400, 7 / 400, 57 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 3 / 40, 157 / 2000, 97 / 1000],
        ds := [4271 / 100000000, 9113 / 50000000, 9999 / 10000000, 33807 / 20000000, 225381 / 100000000, 75127 / 25000000, 200339 / 50000000, 267119 / 50000000, 356159 / 50000000, 129857 / 10000000],
        B' := 58741 / 100,
        cert := { m := 1174, r := 41 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (3 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (171 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (161 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (38 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (247 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (26 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (9 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (163 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (159 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (173 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (154 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (309 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (111 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (81 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (799 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (79 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (231 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (57 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 365090000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000, 117 / 1000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 34949 / 10000000, 1893 / 400000, 631 / 100000, 42067 / 5000000, 112179 / 10000000, 37393 / 2500000],
        B' := 53671 / 100,
        cert := { m := 1073, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (147 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (43 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (199 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (63 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (313 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (377 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (221 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (47 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (609 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (189 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (909 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (77 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (21 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (68 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (84 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (58 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (79 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (43 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (279 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (173 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (74 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (223 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (153 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (208 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (539 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (153 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (27) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (204 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (559 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (759 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (261 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (231 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (349 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (478 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (18) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (209 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (739 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (112) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 937510000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000, 117 / 1000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 34949 / 10000000, 1893 / 400000, 631 / 100000, 42067 / 5000000, 112179 / 10000000, 37393 / 2500000],
        B' := 52591 / 100,
        cert := { m := 1051, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (373 / 500) { m := 1073, r := 0, t := 1 } 537 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i5_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w11_4 chain_17_P_i5_r6 = true := by
  decide +kernel

def chain_17_P_i5_r7 : WIntervalChainRat := {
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
        Rs := [1 / 306, 21 / 2000, 9 / 400, 67 / 2000, 191 / 4000, 237 / 4000, 7 / 100, 157 / 2000, 99 / 1000],
        ds := [4271 / 100000000, 2489 / 6250000, 9899 / 6250000, 29327 / 12500000, 156411 / 50000000, 52137 / 12500000, 556129 / 100000000, 370753 / 50000000, 727677 / 50000000],
        B' := 109291 / 200,
        cert := { m := 1092, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (27 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (149 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (48 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (119 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (117 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (177 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (249 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (333 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (427 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (84 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (473 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (158 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (71 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (273 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (114 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (69 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (973 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (63 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (73 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (28 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (187 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (71 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (158 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (121 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (203 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (131 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (77 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (223 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (171 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 1952400000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000, 401 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 34949 / 10000000, 23973 / 5000000, 63929 / 10000000, 85239 / 10000000, 28413 / 2500000],
        B' := 51627 / 100,
        cert := { m := 1032, r := 27 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (131 / 100) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (149 / 50) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((2, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (293 / 50) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((3, 11), .pdd (169 / 25) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((3, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (119 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 10), .pdd (141 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 11), .pdd (163 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((7, 6), .pdd (232 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 7), .pdd (65) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 8), .pdd (851 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 9), .pdd (105) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((7, 10), .pdd (125) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 5), .pdd (577 / 10) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 6), .pdd (424 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 7), .pdd (119) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 8), .pdd (156) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((8, 9), .pdd (192) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 5), .pdd (494 / 5) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 6), .pdd (145) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 7), .pdd (203) { m := 1092, r := 0, t := 1 } 547 0 0 1),
        ((9, 8), .pdd (266) { m := 1092, r := 0, t := 1 } 547 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i5_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w11_4 chain_17_P_i5_r7 = true := by
  decide +kernel

def chain_17_P_i5_r8 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 200, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000, 341 / 4000],
        ds := [4271 / 100000000, 85719 / 100000000, 199931 / 100000000, 10663 / 4000000, 177717 / 50000000, 485221 / 100000000, 323481 / 50000000, 107827 / 12500000],
        B' := 105297 / 200,
        cert := { m := 1052, r := 97 / 100, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 10), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (241 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (369 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (471 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (283 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (87 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (154 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (821 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (21 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (169 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (291 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (447 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (127 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (169 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (159 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (653 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (113 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (173 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (49 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (43 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (291 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (119 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (103 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (158 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i5_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w11_4 chain_17_P_i5_r8 = true := by
  decide +kernel

def chain_17_P_i5_r9 : WIntervalChainRat := {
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
        Rs := [1 / 200, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000, 287 / 4000],
        ds := [999 / 10000000, 13251 / 10000000, 4417 / 2500000, 973 / 400000, 34949 / 10000000, 1229 / 250000, 65547 / 10000000],
        B' := 100637 / 200,
        cert := { m := 1006, r := 37 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (27 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (159 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (37 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (19 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (521 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (669 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (823 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (983 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (171 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (58 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (149 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (183 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (119 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (88 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (239 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (153 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (377 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (139 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (231 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (339 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (461 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (591 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i5_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w11_4 chain_17_P_i5_r9 = true := by
  decide +kernel

def chain_17_P_i5_r10 : WIntervalChainRat := {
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
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000, 237 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 34949 / 10000000, 9843 / 2000000],
        B' := 97753 / 200,
        cert := { m := 977, r := 53 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (73 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (153 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (339 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (152 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (697 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (196 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (147 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (84 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (114 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (139 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (327 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (75 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (367 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (47) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (286 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (336 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (77) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i5_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w11_4 chain_17_P_i5_r10 = true := by
  decide +kernel

def chain_17_P_i5_r11 : WIntervalChainRat := {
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
        Rs := [9 / 1000, 19 / 1000, 113 / 4000, 3 / 80, 191 / 4000],
        ds := [3239 / 10000000, 5599 / 5000000, 437 / 250000, 973 / 400000, 34949 / 10000000],
        B' := 5129 / 10,
        cert := { m := 1025, r := 4 / 5, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (61 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (27 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (224 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (109 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (64 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (157 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (121 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (143 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i5_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w11_4 chain_17_P_i5_r11 = true := by
  decide +kernel

def caps_17_w3_1_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (3, 80), (19, 400), (47, 800), (57, 800), (169, 2000), (199, 2000), (29, 250), (27, 200), (157, 1000), (367, 2000), (869, 4000), (527, 2000), (0, 1)]
def caps_17_w3_1 : List ℚ := ratCapsToList caps_17_w3_1_pairs
theorem caps_17_w3_1_ok : checkRatCapsNatDyadic 17 2048 3 1 caps_17_w3_1_pairs = true := by
  decide +kernel

def chain_17_P_i6_r4 : WIntervalChainRat := {
  r := 4,
  X := 584936 / 2331,
  Dcell := 253,
  W_lo := 11 / 4,
  W_hi := 3,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126, 1 / 9],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000, 377891 / 20000000],
    B' := 132181 / 200,
    cert := { m := 1321, r := 81 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 6829200000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 80, 23 / 1000, 31 / 1000, 83 / 2000, 1 / 20, 123 / 2000, 77 / 1000, 157 / 2000, 37 / 400, 1 / 9],
        ds := [4271 / 100000000, 1877 / 12500000, 8641 / 20000000, 123347 / 100000000, 164463 / 100000000, 43857 / 20000000, 14619 / 5000000, 389841 / 100000000, 129947 / 25000000, 693051 / 100000000, 14961 / 1562500, 75781 / 5000000],
        B' := 127103 / 200,
        cert := { m := 1271, r := 3 / 100, t := 2 }
      },
      closures := [
        ((3, 13), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (227 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (89 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (67 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (91 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (547 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (53 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (491 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (403 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (499 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (231 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (89 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (157 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (88 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (569 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 344470000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 9 / 500, 31 / 1000, 39 / 1000, 13 / 250, 123 / 2000, 157 / 2000, 167 / 2000, 51 / 500, 51 / 500, 237 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 107089 / 100000000, 14847 / 10000000, 197961 / 100000000, 65987 / 25000000, 351931 / 100000000, 234621 / 50000000, 625657 / 100000000, 83421 / 10000000, 27807 / 2500000, 1483041 / 100000000],
        B' := 122807 / 200,
        cert := { m := 1228, r := 7 / 100, t := 2 }
      },
      closures := [
        ((2, 15), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (119 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (74 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (201 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (539 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (551 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (763 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (129 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (121 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (793 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (44 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (191 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (213 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (491 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (37 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (619 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (143 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (269 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (202 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 27516000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000, 29 / 250, 27 / 200, 137 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 148357 / 100000000, 19781 / 10000000, 263747 / 100000000, 351663 / 100000000, 93777 / 20000000, 31259 / 5000000, 416787 / 50000000, 1111433 / 100000000, 1481911 / 100000000, 987941 / 50000000],
        B' := 2909 / 5,
        cert := { m := 1163, r := 3 / 5, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (143 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (71 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (251 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (159 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (101 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (54 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (319 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (109 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (141 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (357 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (112 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (661 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (226 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (117 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (273 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (263 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (216 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (64 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (35 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (101 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (251 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (969 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (159 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (47 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (69 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (429 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (83 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (136 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (111 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (69 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (133 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (213 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (411 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (102 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (511 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (99 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 620260000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000, 29 / 250, 27 / 200, 157 / 1000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 8499 / 2500000, 45987 / 10000000, 61317 / 10000000, 81757 / 10000000, 10901 / 1000000, 145347 / 10000000, 193797 / 10000000, 64599 / 2500000],
        B' := 109111 / 200,
        cert := { m := 1091, r := 11 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (109 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (39 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (62 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (399 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((12, 3), .pdd (54 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (242 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (107) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 8724100000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000, 29 / 250, 27 / 200, 157 / 1000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 8499 / 2500000, 45987 / 10000000, 61317 / 10000000, 81757 / 10000000, 10901 / 1000000, 145347 / 10000000, 193797 / 10000000, 64599 / 2500000],
        B' := 106951 / 200,
        cert := { m := 1069, r := 51 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (459 / 500) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((1, 15), .pdd (103 / 100) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i6_r4_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w3_1 chain_17_P_i6_r4 = true := by
  decide +kernel

def chain_17_P_i6_r5 : WIntervalChainRat := {
  r := 5,
  X := 496502000 / 61257,
  Dcell := 4295,
  W_lo := 11 / 4,
  W_hi := 3,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 65671 / 100,
    cert := { m := 1313, r := 21 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 2190500000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 17 / 500, 19 / 400, 113 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 169653 / 10000000],
        B' := 15527 / 25,
        cert := { m := 1242, r := 4 / 25, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (267 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (29 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (187 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (293 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (429 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (1167 / 1000) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (21 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (529 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (127 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (229 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (184 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (76 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (323 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (58 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (957 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (497 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (27 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (69 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (138 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 33134000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 47 / 2000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000, 51 / 500, 53 / 400],
        ds := [4271 / 100000000, 44123 / 100000000, 38129 / 25000000, 40671 / 20000000, 13557 / 5000000, 4519 / 1250000, 482027 / 100000000, 642703 / 100000000, 428469 / 50000000, 142823 / 12500000, 2860613 / 100000000],
        B' := 114103 / 200,
        cert := { m := 1141, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 14), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (3) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (171 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (259 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (181 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (127 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (27 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (209 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (71 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (537 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (751 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (21 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (403 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (137 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (52 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (29 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (139 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (92 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (743 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (63 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (191 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (119 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (629 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (127 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (108 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (6) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (159 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (32) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (287 / 200) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (609 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (161 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 86397000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000, 29 / 250, 27 / 200],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 973 / 400000, 8499 / 2500000, 46093 / 10000000, 30729 / 5000000, 16389 / 2000000, 5463 / 500000, 145681 / 10000000, 97121 / 5000000],
        B' := 107223 / 200,
        cert := { m := 1072, r := 23 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (13 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (121 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (98 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (117 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (136 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((10, 4), .pdd (753 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (132) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (193) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (256) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (111) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (195) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (286) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i6_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w3_1 chain_17_P_i6_r5 = true := by
  decide +kernel

def chain_17_P_i6_r6 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 400, 7 / 400, 57 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 3 / 40, 157 / 2000, 97 / 1000],
        ds := [4271 / 100000000, 9113 / 50000000, 9999 / 10000000, 33807 / 20000000, 225381 / 100000000, 75127 / 25000000, 200339 / 50000000, 267119 / 50000000, 356159 / 50000000, 129857 / 10000000],
        B' := 58649 / 100,
        cert := { m := 1172, r := 49 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (3 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (171 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (161 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (38 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (247 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (26 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (9 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (163 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (159 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (173 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (154 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (309 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (111 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (81 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (799 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (79 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (231 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (57 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 365090000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000, 29 / 250],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 8499 / 2500000, 5807 / 1250000, 30971 / 5000000, 8259 / 1000000, 110121 / 10000000, 146829 / 10000000],
        B' := 53681 / 100,
        cert := { m := 1073, r := 31 / 50, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (147 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (43 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (199 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (63 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (313 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (377 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (221 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (47 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (609 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (189 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (909 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (777 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (53 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (137 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (17) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (161 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (219 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (142 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (176 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (15) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (227 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (311 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (423 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (274 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (157 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (277 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (419 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (573 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (389 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (134 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (473 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (143 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (979 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (93 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (431 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (761 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (115) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 1057400000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000, 29 / 250],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 8499 / 2500000, 5807 / 1250000, 30971 / 5000000, 8259 / 1000000, 110121 / 10000000, 146829 / 10000000],
        B' := 52601 / 100,
        cert := { m := 1052, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 14), .pdd (733 / 1000) { m := 1073, r := 0, t := 1 } 537 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i6_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w3_1 chain_17_P_i6_r6 = true := by
  decide +kernel

def chain_17_P_i6_r7 : WIntervalChainRat := {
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
        Rs := [1 / 306, 21 / 2000, 9 / 400, 67 / 2000, 19 / 400, 47 / 800, 7 / 100, 157 / 2000, 99 / 1000],
        ds := [4271 / 100000000, 2489 / 6250000, 9899 / 6250000, 29327 / 12500000, 156411 / 50000000, 52137 / 12500000, 556129 / 100000000, 370753 / 50000000, 727677 / 50000000],
        B' := 2183 / 4,
        cert := { m := 1091, r := 1 / 2, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (27 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (149 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (48 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (119 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (117 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (177 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (249 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (333 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (427 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (56 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (339 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (477 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (319 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (29 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (139 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (116 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (351 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (99 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (63 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (73 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (28 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (187 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (71 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (158 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (121 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (203 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (131 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (77 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (223 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (171 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 1952400000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000, 199 / 2000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 8499 / 2500000, 47169 / 10000000, 15723 / 2500000, 5241 / 625000, 111809 / 10000000],
        B' := 12909 / 25,
        cert := { m := 1032, r := 18 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (5 / 4) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (14 / 5) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((2, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (543 / 100) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((3, 11), .pdd (158 / 25) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((3, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (109 / 10) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((4, 10), .pdd (131 / 10) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((4, 11), .pdd (153 / 10) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((7, 6), .pdd (413 / 10) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((7, 7), .pdd (591 / 10) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((7, 8), .pdd (393 / 5) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((7, 9), .pdd (492 / 5) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((7, 10), .pdd (118) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((8, 5), .pdd (251 / 5) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((8, 6), .pdd (761 / 10) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((8, 7), .pdd (109) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((8, 8), .pdd (145) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((8, 9), .pdd (181) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((9, 5), .pdd (429 / 5) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((9, 6), .pdd (130) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((9, 7), .pdd (186) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((9, 8), .pdd (247) { m := 1091, r := 0, t := 1 } 546 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i6_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w3_1 chain_17_P_i6_r7 = true := by
  decide +kernel

def chain_17_P_i6_r8 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 200, 113 / 4000, 3 / 80, 19 / 400, 47 / 800, 57 / 800, 169 / 2000],
        ds := [4271 / 100000000, 85719 / 100000000, 39523 / 20000000, 263487 / 100000000, 87829 / 25000000, 29697 / 6250000, 9899 / 1562500, 168943 / 20000000],
        B' := 105463 / 200,
        cert := { m := 1054, r := 63 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 10), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (241 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (369 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (471 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (143 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (439 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (621 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (829 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (53 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (86 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (593 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (91 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (129 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (81 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (166 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (57 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (88 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (249 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (221 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (149 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (61 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (211 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (162 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i6_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w3_1 chain_17_P_i6_r8 = true := by
  decide +kernel

def chain_17_P_i6_r9 : WIntervalChainRat := {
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
        Rs := [1 / 200, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400, 47 / 800, 57 / 800],
        ds := [999 / 10000000, 13251 / 10000000, 4417 / 2500000, 973 / 400000, 8499 / 2500000, 47807 / 10000000, 64993 / 10000000],
        B' := 50373 / 100,
        cert := { m := 1007, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (27 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (159 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (37 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (19 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (521 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (669 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (823 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (983 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (431 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (117 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (15) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (37 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (121 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (179 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (243 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (156 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (192 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (141 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (117 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (69 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (469 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (301 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i6_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w3_1 chain_17_P_i6_r9 = true := by
  decide +kernel

def chain_17_P_i6_r10 : WIntervalChainRat := {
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
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400, 47 / 800],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 8499 / 2500000, 47807 / 10000000],
        B' := 19533 / 40,
        cert := { m := 976, r := 13 / 20, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (73 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (153 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (339 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (152 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (697 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (196 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (147 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (84 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (231 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (281 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (33) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (189 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (187 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (239 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (291 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (342 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (392 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i6_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w3_1 chain_17_P_i6_r10 = true := by
  decide +kernel

def chain_17_P_i6_r11 : WIntervalChainRat := {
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
        Rs := [9 / 1000, 19 / 1000, 113 / 4000, 3 / 80, 19 / 400],
        ds := [3239 / 10000000, 5599 / 5000000, 437 / 250000, 973 / 400000, 8499 / 2500000],
        B' := 102443 / 200,
        cert := { m := 1024, r := 43 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (61 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (27 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (224 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (109 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (64 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (159 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (201 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (49 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (144 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i6_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w3_1 chain_17_P_i6_r11 = true := by
  decide +kernel

def caps_17_w7_2_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (3, 80), (189, 4000), (29, 500), (281, 4000), (167, 2000), (393, 4000), (229, 2000), (533, 4000), (31, 200), (29, 160), (859, 4000), (1043, 4000), (0, 1)]
def caps_17_w7_2 : List ℚ := ratCapsToList caps_17_w7_2_pairs
theorem caps_17_w7_2_ok : checkRatCapsNatDyadic 17 2048 7 2 caps_17_w7_2_pairs = true := by
  decide +kernel

def chain_17_P_i7_r4 : WIntervalChainRat := {
  r := 4,
  X := 132940 / 657,
  Dcell := 253,
  W_lo := 3,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126, 1 / 9],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000, 377891 / 20000000],
    B' := 26363 / 40,
    cert := { m := 1318, r := 3 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 6829200000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 80, 23 / 1000, 31 / 1000, 83 / 2000, 1 / 20, 123 / 2000, 77 / 1000, 157 / 2000, 37 / 400, 1 / 9],
        ds := [4271 / 100000000, 1877 / 12500000, 8641 / 20000000, 123347 / 100000000, 164463 / 100000000, 43857 / 20000000, 14619 / 5000000, 389841 / 100000000, 129947 / 25000000, 693051 / 100000000, 14961 / 1562500, 75781 / 5000000],
        B' := 126737 / 200,
        cert := { m := 1267, r := 37 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (227 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (89 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (67 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (91 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (547 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (53 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (491 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (403 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (499 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (231 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (89 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (157 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (88 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (569 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 344470000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 9 / 500, 31 / 1000, 39 / 1000, 13 / 250, 123 / 2000, 157 / 2000, 167 / 2000, 51 / 500, 51 / 500, 237 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 107089 / 100000000, 14847 / 10000000, 197961 / 100000000, 65987 / 25000000, 351931 / 100000000, 234621 / 50000000, 625657 / 100000000, 83421 / 10000000, 27807 / 2500000, 1483041 / 100000000],
        B' := 122441 / 200,
        cert := { m := 1224, r := 41 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (119 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (74 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (201 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (539 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (551 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (763 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (129 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (121 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (793 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (44 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (191 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (213 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (491 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (37 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (619 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (143 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (269 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (202 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 27516000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000, 229 / 2000, 533 / 4000, 137 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 148357 / 100000000, 19781 / 10000000, 263747 / 100000000, 351663 / 100000000, 93777 / 20000000, 31259 / 5000000, 416787 / 50000000, 1111433 / 100000000, 1481911 / 100000000, 987941 / 50000000],
        B' := 57997 / 100,
        cert := { m := 1159, r := 47 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (143 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (71 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (251 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (159 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (101 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (109 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (161 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (22 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (57 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (721 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (14 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (23 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (679 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (929 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (12) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (141 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (109 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (179 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (66 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (181 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (209 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (519 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (33 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (243 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (359 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (893 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (283 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (3 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (581 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (29 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (279 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (56 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (216 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (43 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (511 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (99 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 620260000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000, 229 / 2000, 533 / 4000, 31 / 200],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 33049 / 10000000, 22377 / 5000000, 59673 / 10000000, 15913 / 2000000, 106087 / 10000000, 2829 / 200000, 188601 / 10000000, 251469 / 10000000],
        B' := 109117 / 200,
        cert := { m := 1091, r := 17 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (109 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (39 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (62 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (399 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((12, 3), .pdd (113 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (511 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (112) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 10855000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000, 229 / 2000, 533 / 4000, 31 / 200],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 33049 / 10000000, 22377 / 5000000, 59673 / 10000000, 15913 / 2000000, 106087 / 10000000, 2829 / 200000, 188601 / 10000000, 251469 / 10000000],
        B' := 106957 / 200,
        cert := { m := 1069, r := 57 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (879 / 1000) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((1, 15), .pdd (493 / 500) { m := 1091, r := 0, t := 1 } 546 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i7_r4_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_2 chain_17_P_i7_r4 = true := by
  decide +kernel

def chain_17_P_i7_r5 : WIntervalChainRat := {
  r := 5,
  X := 248251000 / 36171,
  Dcell := 4295,
  W_lo := 3,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 131059 / 200,
    cert := { m := 1310, r := 59 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 2190500000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 17 / 500, 19 / 400, 113 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 169653 / 10000000],
        B' := 61967 / 100,
        cert := { m := 1239, r := 17 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (267 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (29 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (187 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (293 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (429 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (1167 / 1000) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (21 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (529 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (127 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (229 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (184 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (76 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (323 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (58 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (957 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (497 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (27 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (69 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (138 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 33134000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 47 / 2000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000, 51 / 500, 53 / 400],
        ds := [4271 / 100000000, 44123 / 100000000, 38129 / 25000000, 40671 / 20000000, 13557 / 5000000, 4519 / 1250000, 482027 / 100000000, 642703 / 100000000, 428469 / 50000000, 142823 / 12500000, 2860613 / 100000000],
        B' := 5691 / 10,
        cert := { m := 1138, r := 1 / 5, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (3) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (173 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (131 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (183 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (128 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (681 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (43 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (73 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (138 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (193 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (54 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (207 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (209 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (709 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (107 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (15) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (381 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (192 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (13) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (99 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (247 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (131 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (66 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (112 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (6) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (159 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (32) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (287 / 200) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (609 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (161 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 86397000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000, 229 / 2000, 533 / 4000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 973 / 400000, 33049 / 10000000, 44807 / 10000000, 59743 / 10000000, 39829 / 5000000, 106211 / 10000000, 28323 / 2000000, 9441 / 500000],
        B' := 107277 / 200,
        cert := { m := 1072, r := 77 / 100, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (13 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (121 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (98 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (117 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (136 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((10, 4), .pdd (394 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (138) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (203) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (268) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (117) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (205) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (301) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i7_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_2 chain_17_P_i7_r5 = true := by
  decide +kernel

def chain_17_P_i7_r6 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 400, 7 / 400, 57 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 3 / 40, 157 / 2000, 97 / 1000],
        ds := [4271 / 100000000, 9113 / 50000000, 9999 / 10000000, 33807 / 20000000, 225381 / 100000000, 75127 / 25000000, 200339 / 50000000, 267119 / 50000000, 356159 / 50000000, 129857 / 10000000],
        B' := 11713 / 20,
        cert := { m := 1171, r := 3 / 10, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (3 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (171 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (161 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (38 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (247 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (26 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (9 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (163 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (159 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (173 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (154 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (309 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (111 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (81 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (799 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (79 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (231 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (57 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 365090000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000, 229 / 2000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 973 / 400000, 33049 / 10000000, 45121 / 10000000, 30081 / 5000000, 10027 / 1250000, 21391 / 2000000, 142607 / 10000000],
        B' := 10749 / 20,
        cert := { m := 1074, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (147 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (43 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (199 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (63 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (313 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (377 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (221 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (47 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (609 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (189 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (909 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (196 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (107 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (69 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (121 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (83 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (45 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (146 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (181 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (78 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (47 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (161 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (219 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (567 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (81 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (143 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (433 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (296 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (161 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (279 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (246 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (372 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (102) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (39 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (451 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (797 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (120) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 1258400000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000, 229 / 2000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 33049 / 10000000, 45121 / 10000000, 30081 / 5000000, 10027 / 1250000, 21391 / 2000000, 142607 / 10000000],
        B' := 10533 / 20,
        cert := { m := 1053, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (741 / 1000) { m := 1074, r := 0, t := 1 } 538 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i7_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_2 chain_17_P_i7_r6 = true := by
  decide +kernel

def chain_17_P_i7_r7 : WIntervalChainRat := {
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
        Rs := [1 / 306, 21 / 2000, 9 / 400, 67 / 2000, 189 / 4000, 29 / 500, 281 / 4000, 157 / 2000, 393 / 4000],
        ds := [4271 / 100000000, 2489 / 6250000, 9899 / 6250000, 29327 / 12500000, 156411 / 50000000, 52137 / 12500000, 556129 / 100000000, 370753 / 50000000, 279237 / 20000000],
        B' := 109053 / 200,
        cert := { m := 1090, r := 53 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (27 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (149 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (48 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (119 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (117 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (177 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (249 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (333 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (427 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (27 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (171 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (241 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (161 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (149 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (57 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (477 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (361 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (51 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (289 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (111 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (927 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (14) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (158 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (121 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (203 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (27 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (197 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (457 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (88 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 2035100000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000, 393 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 33049 / 10000000, 11313 / 2500000, 478 / 78125, 81579 / 10000000, 27193 / 2500000],
        B' := 103363 / 200,
        cert := { m := 1033, r := 63 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (119 / 100) { m := 1090, r := 0, t := 1 } 546 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (133 / 50) { m := 1090, r := 0, t := 1 } 546 0 0 1),
        ((2, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (509 / 100) { m := 1090, r := 0, t := 1 } 546 0 0 1),
        ((3, 11), .pdd (149 / 25) { m := 1090, r := 0, t := 1 } 546 0 0 1),
        ((3, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (51 / 5) { m := 1090, r := 0, t := 1 } 546 0 0 1),
        ((4, 10), .pdd (123 / 10) { m := 1090, r := 0, t := 1 } 546 0 0 1),
        ((4, 11), .pdd (72 / 5) { m := 1090, r := 0, t := 1 } 546 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((8, 5), .pdd (453 / 10) { m := 1090, r := 0, t := 1 } 546 0 0 1),
        ((8, 6), .pdd (703 / 10) { m := 1090, r := 0, t := 1 } 546 0 0 1),
        ((8, 7), .pdd (102) { m := 1090, r := 0, t := 1 } 546 0 0 1),
        ((8, 8), .pdd (138) { m := 1090, r := 0, t := 1 } 546 0 0 1),
        ((8, 9), .pdd (174) { m := 1090, r := 0, t := 1 } 546 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i7_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_2 chain_17_P_i7_r7 = true := by
  decide +kernel

def chain_17_P_i7_r8 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 200, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000, 167 / 2000],
        ds := [4271 / 100000000, 85719 / 100000000, 193701 / 100000000, 64567 / 25000000, 172179 / 50000000, 57393 / 12500000, 123699 / 20000000, 41233 / 5000000],
        B' := 21141 / 40,
        cert := { m := 1057, r := 1 / 20, t := 2 }
      },
      closures := [
        ((2, 13), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 10), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (241 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (369 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (471 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (289 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (443 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (627 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (837 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (107 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (353 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (609 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (187 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (66 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (177 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (67 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (687 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (119 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (91 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (129 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (57 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (617 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (63 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (109 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (67 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i7_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_2 chain_17_P_i7_r8 = true := by
  decide +kernel

def chain_17_P_i7_r9 : WIntervalChainRat := {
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
        Rs := [1 / 200, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500, 281 / 4000],
        ds := [999 / 10000000, 13251 / 10000000, 4417 / 2500000, 973 / 400000, 33049 / 10000000, 11313 / 2500000, 15709 / 2500000],
        B' := 12618 / 25,
        cert := { m := 1009, r := 11 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (27 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (159 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (37 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (19 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (521 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (669 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (823 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (983 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (87 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (76 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (187 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (92 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (249 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (32) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (197 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (73 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (243 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (357 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (97 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (623 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i7_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_2 chain_17_P_i7_r9 = true := by
  decide +kernel

def chain_17_P_i7_r10 : WIntervalChainRat := {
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
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 29 / 500],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 33049 / 10000000, 11313 / 2500000],
        B' := 97639 / 200,
        cert := { m := 976, r := 39 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (73 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (153 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (339 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (152 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (697 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (196 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (147 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (84 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (233 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (283 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (333 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (191 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (192 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (491 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (299 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (703 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (403 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i7_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_2 chain_17_P_i7_r10 = true := by
  decide +kernel

def chain_17_P_i7_r11 : WIntervalChainRat := {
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
        Rs := [9 / 1000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000],
        ds := [3239 / 10000000, 5599 / 5000000, 437 / 250000, 973 / 400000, 33049 / 10000000],
        B' := 102323 / 200,
        cert := { m := 1023, r := 23 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (61 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (27 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (224 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (109 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (64 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (16) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (203 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (247 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (291 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i7_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w7_2 chain_17_P_i7_r11 = true := by
  decide +kernel

def caps_17_w9_2_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (19, 1000), (113, 4000), (3, 80), (189, 4000), (23, 400), (11, 160), (327, 4000), (12, 125), (449, 4000), (261, 2000), (19, 125), (89, 500), (169, 800), (257, 1000), (0, 1)]
def caps_17_w9_2 : List ℚ := ratCapsToList caps_17_w9_2_pairs
theorem caps_17_w9_2_ok : checkRatCapsNatDyadic 17 2048 9 2 caps_17_w9_2_pairs = true := by
  decide +kernel

def chain_17_P_i8_r4 : WIntervalChainRat := {
  r := 4,
  X := 365585 / 2724,
  Dcell := 253,
  W_lo := 7 / 2,
  W_hi := 9 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126, 1 / 9],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000, 377891 / 20000000],
    B' := 131117 / 200,
    cert := { m := 1311, r := 17 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 6829200000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 80, 23 / 1000, 31 / 1000, 83 / 2000, 1 / 20, 123 / 2000, 77 / 1000, 157 / 2000, 37 / 400, 1 / 9],
        ds := [4271 / 100000000, 1877 / 12500000, 8641 / 20000000, 123347 / 100000000, 164463 / 100000000, 43857 / 20000000, 14619 / 5000000, 389841 / 100000000, 129947 / 25000000, 693051 / 100000000, 14961 / 1562500, 75781 / 5000000],
        B' := 126039 / 200,
        cert := { m := 1260, r := 39 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (227 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (89 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (67 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (91 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (547 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (53 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (491 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (403 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (499 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (231 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (89 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (157 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (88 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (569 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 344470000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 9 / 500, 31 / 1000, 39 / 1000, 13 / 250, 123 / 2000, 157 / 2000, 167 / 2000, 51 / 500, 51 / 500, 237 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 107089 / 100000000, 14847 / 10000000, 197961 / 100000000, 65987 / 25000000, 351931 / 100000000, 234621 / 50000000, 625657 / 100000000, 83421 / 10000000, 27807 / 2500000, 1483041 / 100000000],
        B' := 121743 / 200,
        cert := { m := 1217, r := 43 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (119 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (74 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (201 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (539 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (551 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (763 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (129 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (121 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (793 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (44 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (191 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (213 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (491 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (37 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (619 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (143 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (269 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (202 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 27516000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125, 449 / 4000, 261 / 2000, 137 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 148357 / 100000000, 19781 / 10000000, 263747 / 100000000, 351663 / 100000000, 93777 / 20000000, 31259 / 5000000, 416787 / 50000000, 1111433 / 100000000, 1481911 / 100000000, 987941 / 50000000],
        B' := 14412 / 25,
        cert := { m := 1152, r := 24 / 25, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (143 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (71 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (251 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (159 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (101 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (109 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (161 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (22 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (57 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (721 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (57 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (117 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (691 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (473 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (61 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (149 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (287 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (943 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (139 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (19) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (551 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (53 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (35 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (129 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (193 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (961 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (37 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (152 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (623 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (31 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (299 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (121 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (937 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (233 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (511 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (99 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 620260000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125, 449 / 4000, 261 / 2000, 19 / 125],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 12037 / 5000000, 32099 / 10000000, 42799 / 10000000, 28533 / 5000000, 76089 / 10000000, 101453 / 10000000, 135271 / 10000000, 90181 / 5000000, 9717 / 400000],
        B' := 545,
        cert := { m := 1090, r := 0, t := 1 }
      },
      closures := [
        ((1, 16), .pdd (109 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (39 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (62 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (399 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((12, 3), .pdd (123 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (111 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (122) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 15283000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125, 449 / 4000, 261 / 2000, 19 / 125],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 12037 / 5000000, 32099 / 10000000, 42799 / 10000000, 28533 / 5000000, 76089 / 10000000, 101453 / 10000000, 135271 / 10000000, 90181 / 5000000, 9717 / 400000],
        B' := 2671 / 5,
        cert := { m := 1068, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (391 / 500) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((1, 15), .pdd (221 / 250) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i8_r4_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_2 chain_17_P_i8_r4 = true := by
  decide +kernel

def chain_17_P_i8_r5 : WIntervalChainRat := {
  r := 5,
  X := 99300400 / 21813,
  Dcell := 4295,
  W_lo := 7 / 2,
  W_hi := 9 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 130361 / 200,
    cert := { m := 1303, r := 61 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 2190500000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 17 / 500, 19 / 400, 113 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 169653 / 10000000],
        B' := 30809 / 50,
        cert := { m := 1232, r := 9 / 25, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (267 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (29 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (187 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (293 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (429 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (1167 / 1000) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (21 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (529 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (127 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (229 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (184 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (76 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (323 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (58 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (957 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (497 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (27 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (69 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (138 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 33134000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 47 / 2000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125, 51 / 500, 261 / 2000],
        ds := [4271 / 100000000, 44123 / 100000000, 38129 / 25000000, 40671 / 20000000, 13557 / 5000000, 4519 / 1250000, 482027 / 100000000, 642703 / 100000000, 428469 / 50000000, 142823 / 12500000, 1325117 / 50000000],
        B' := 28313 / 50,
        cert := { m := 1132, r := 13 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (3) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (173 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (131 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (183 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (128 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (681 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (219 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (371 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (281 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (393 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (11) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (109 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (22 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (187 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (113 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (79 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (101 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (163 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (69 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (21) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (133 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (141 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (71 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (241 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (6) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (159 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (32) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (38 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (323 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (171 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 93255000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125, 449 / 4000, 261 / 2000],
        ds := [2249 / 10000000, 3047 / 2500000, 437 / 250000, 12037 / 5000000, 32099 / 10000000, 42799 / 10000000, 28533 / 5000000, 76089 / 10000000, 101453 / 10000000, 135271 / 10000000, 90181 / 5000000],
        B' := 53557 / 100,
        cert := { m := 1071, r := 7 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (29 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (129 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (52 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (119 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (67 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (383 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (229 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (267 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((10, 4), .pdd (399 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (141) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (209) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (278) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i8_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_2 chain_17_P_i8_r5 = true := by
  decide +kernel

def chain_17_P_i8_r6 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 400, 7 / 400, 57 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 3 / 40, 157 / 2000, 97 / 1000],
        ds := [4271 / 100000000, 9113 / 50000000, 9999 / 10000000, 33807 / 20000000, 225381 / 100000000, 75127 / 25000000, 200339 / 50000000, 267119 / 50000000, 356159 / 50000000, 129857 / 10000000],
        B' := 116749 / 200,
        cert := { m := 1167, r := 49 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (3 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (171 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (161 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (38 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (247 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (26 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (9 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (163 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (159 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (173 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (154 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (309 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (111 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (81 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (799 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (79 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (231 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (57 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 365090000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125, 449 / 4000],
        ds := [809 / 10000000, 3333 / 2500000, 1111 / 625000, 24237 / 10000000, 8079 / 2500000, 43089 / 10000000, 57453 / 10000000, 19151 / 2500000, 102139 / 10000000, 68093 / 5000000],
        B' := 21509 / 40,
        cert := { m := 1075, r := 9 / 20, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (147 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (43 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (199 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (63 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (313 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (377 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (221 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (47 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (609 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (189 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (909 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (196 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (107 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (69 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (123 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (169 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (229 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (297 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (369 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (82 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (124 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (339 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (461 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (299 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (152 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (459 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (314 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (427 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (30) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (53) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (801 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (110) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (209 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (483 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (427 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (129) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 1626200000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125, 449 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 24237 / 10000000, 8079 / 2500000, 43089 / 10000000, 57453 / 10000000, 19151 / 2500000, 102139 / 10000000, 68093 / 5000000],
        B' := 21077 / 40,
        cert := { m := 1053, r := 17 / 20, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (717 / 1000) { m := 1075, r := 0, t := 1 } 538 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i8_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_2 chain_17_P_i8_r6 = true := by
  decide +kernel

def chain_17_P_i8_r7 : WIntervalChainRat := {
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
        Rs := [1 / 306, 21 / 2000, 9 / 400, 67 / 2000, 189 / 4000, 23 / 400, 11 / 160, 157 / 2000, 12 / 125],
        ds := [4271 / 100000000, 2489 / 6250000, 9899 / 6250000, 29327 / 12500000, 156411 / 50000000, 52137 / 12500000, 556129 / 100000000, 370753 / 50000000, 1221377 / 100000000],
        B' := 54491 / 100,
        cert := { m := 1089, r := 41 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (27 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (149 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (48 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (119 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (117 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (177 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (249 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (333 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (427 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (27 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (171 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (241 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (161 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (291 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (97 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (147 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (52 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (131 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (61 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (117 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (489 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (74 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (158 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (121 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (203 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (29 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (106 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (983 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (189 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 2326400000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000, 12 / 125],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 24241 / 10000000, 16161 / 5000000, 5387 / 1250000, 28731 / 5000000, 76953 / 10000000, 20521 / 2000000],
        B' := 103497 / 200,
        cert := { m := 1034, r := 97 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (113 / 100) { m := 1089, r := 0, t := 1 } 545 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (249 / 100) { m := 1089, r := 0, t := 1 } 545 0 0 1),
        ((2, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (471 / 100) { m := 1089, r := 0, t := 1 } 545 0 0 1),
        ((3, 11), .pdd (111 / 20) { m := 1089, r := 0, t := 1 } 545 0 0 1),
        ((3, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (933 / 100) { m := 1089, r := 0, t := 1 } 545 0 0 1),
        ((4, 10), .pdd (57 / 5) { m := 1089, r := 0, t := 1 } 545 0 0 1),
        ((4, 11), .pdd (67 / 5) { m := 1089, r := 0, t := 1 } 545 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((8, 5), .pdd (409 / 10) { m := 1089, r := 0, t := 1 } 545 0 0 1),
        ((8, 6), .pdd (653 / 10) { m := 1089, r := 0, t := 1 } 545 0 0 1),
        ((8, 7), .pdd (97) { m := 1089, r := 0, t := 1 } 545 0 0 1),
        ((8, 8), .pdd (133) { m := 1089, r := 0, t := 1 } 545 0 0 1),
        ((8, 9), .pdd (170) { m := 1089, r := 0, t := 1 } 545 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i8_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_2 chain_17_P_i8_r7 = true := by
  decide +kernel

def chain_17_P_i8_r8 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 200, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160, 327 / 4000],
        ds := [4271 / 100000000, 85719 / 100000000, 93207 / 50000000, 248553 / 100000000, 82851 / 25000000, 441873 / 100000000, 147291 / 25000000, 785553 / 100000000],
        B' := 105839 / 200,
        cert := { m := 1058, r := 39 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 10), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (241 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (369 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (471 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (289 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (443 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (627 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (837 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (107 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (18 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (31 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (238 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (27 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (18) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (177 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (29 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (96 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (271 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (121 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (327 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (67 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (231 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (71 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i8_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_2 chain_17_P_i8_r8 = true := by
  decide +kernel

def chain_17_P_i8_r9 : WIntervalChainRat := {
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
        Rs := [1 / 200, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 11 / 160],
        ds := [999 / 10000000, 13251 / 10000000, 4417 / 2500000, 24241 / 10000000, 16161 / 5000000, 5387 / 1250000, 28731 / 5000000],
        B' := 101223 / 200,
        cert := { m := 1012, r := 23 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (27 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (159 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (37 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (19 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (521 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (669 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (823 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (983 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (87 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (76 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (187 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (127 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (187 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (127 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (163 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (401 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (77 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (128 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (377 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (256 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (657 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i8_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_2 chain_17_P_i8_r9 = true := by
  decide +kernel

def chain_17_P_i8_r10 : WIntervalChainRat := {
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
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 4071 / 1250000, 1357 / 312500],
        B' := 19487 / 40,
        cert := { m := 974, r := 7 / 20, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (73 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (153 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (339 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (152 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (697 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (196 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (147 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (84 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (233 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (283 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (333 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (191 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (391 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (609 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (358 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (82) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i8_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_2 chain_17_P_i8_r10 = true := by
  decide +kernel

def chain_17_P_i8_r11 : WIntervalChainRat := {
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
        Rs := [9 / 1000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000],
        ds := [3239 / 10000000, 5599 / 5000000, 437 / 250000, 973 / 400000, 33049 / 10000000],
        B' := 4081 / 8,
        cert := { m := 1020, r := 1 / 4, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (61 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (27 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (224 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (109 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (64 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (16) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (203 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (247 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (291 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i8_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w9_2 chain_17_P_i8_r11 = true := by
  decide +kernel

def chain_17_P_i9_r4 : WIntervalChainRat := {
  r := 4,
  X := 5849360 / 93581,
  Dcell := 253,
  W_lo := 9 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126, 1 / 9],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000, 377891 / 20000000],
    B' := 64909 / 100,
    cert := { m := 1298, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 6829200000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 1 / 80, 23 / 1000, 31 / 1000, 83 / 2000, 1 / 20, 123 / 2000, 77 / 1000, 157 / 2000, 37 / 400, 1 / 9],
        ds := [4271 / 100000000, 1877 / 12500000, 8641 / 20000000, 123347 / 100000000, 164463 / 100000000, 43857 / 20000000, 14619 / 5000000, 389841 / 100000000, 129947 / 25000000, 693051 / 100000000, 14961 / 1562500, 75781 / 5000000],
        B' := 6237 / 10,
        cert := { m := 1247, r := 2 / 5, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (227 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (89 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (67 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (91 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (547 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (53 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (491 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (403 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (499 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (231 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (89 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (157 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (88 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (569 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 344470000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 9 / 500, 31 / 1000, 39 / 1000, 13 / 250, 123 / 2000, 157 / 2000, 167 / 2000, 51 / 500, 51 / 500, 237 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 107089 / 100000000, 14847 / 10000000, 197961 / 100000000, 65987 / 25000000, 351931 / 100000000, 234621 / 50000000, 625657 / 100000000, 83421 / 10000000, 27807 / 2500000, 1483041 / 100000000],
        B' := 30111 / 50,
        cert := { m := 1204, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (119 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (111 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (74 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (201 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (539 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (551 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (763 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (129 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (121 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (793 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (44 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (191 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (213 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (491 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (37 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (619 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (143 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (269 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (36 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (202 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 27516000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000, 137 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 148357 / 100000000, 19781 / 10000000, 263747 / 100000000, 351663 / 100000000, 93777 / 20000000, 31259 / 5000000, 416787 / 50000000, 1111433 / 100000000, 1481911 / 100000000, 987941 / 50000000],
        B' := 113997 / 200,
        cert := { m := 1139, r := 97 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (143 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (71 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (251 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (159 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (101 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (109 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (161 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (22 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (57 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (721 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (57 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (117 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (691 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (473 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (61 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (3) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (579 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (238 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (14) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (96 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (229 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (57 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (11) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (181 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (267 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (409 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (51 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (98 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (323 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (177 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (137 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (17) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (329 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (271 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (21 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (261 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (511 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (99 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 620260000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000, 589 / 4000],
        ds := [809 / 10000000, 6367 / 5000000, 16979 / 10000000, 22639 / 10000000, 15093 / 5000000, 40249 / 10000000, 26833 / 5000000, 14311 / 2000000, 95407 / 10000000, 12721 / 1000000, 84807 / 5000000, 226153 / 10000000],
        B' := 54407 / 100,
        cert := { m := 1088, r := 7 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (109 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (39 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (62 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (399 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((12, 3), .pdd (141 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 4), .pdd (317 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((12, 5), .pdd (139) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 29416000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000, 589 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 8481 / 5000000, 2827 / 1250000, 6031 / 2000000, 40207 / 10000000, 5361 / 1000000, 1787 / 250000, 95307 / 10000000, 127077 / 10000000, 169437 / 10000000, 56479 / 2500000],
        B' := 53283 / 100,
        cert := { m := 1065, r := 33 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (127 / 200) { m := 1088, r := 0, t := 1 } 545 0 0 1),
        ((1, 15), .pdd (91 / 125) { m := 1088, r := 0, t := 1 } 545 0 0 1),
        ((1, 16), .pdd (413 / 500) { m := 1088, r := 0, t := 1 } 545 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i9_r4_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i9_r4 = true := by
  decide +kernel

def chain_17_P_i9_r5 : WIntervalChainRat := {
  r := 5,
  X := 99300400 / 46837,
  Dcell := 4295,
  W_lo := 9 / 2,
  W_hi := 17 / 2,
  initRow := {
    Rs := [1 / 306, 1 / 144, 1 / 90, 1 / 63, 5 / 234, 1 / 36, 7 / 198, 2 / 45, 1 / 18, 5 / 72, 11 / 126],
    ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 51393 / 100000000, 81839 / 100000000, 63 / 50000, 191287 / 100000000, 58029 / 20000000, 1111 / 250000, 1111 / 160000, 559751 / 50000000],
    B' := 64531 / 100,
    cert := { m := 1290, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 2190500000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 17 / 500, 19 / 400, 113 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 169653 / 10000000],
        B' := 121937 / 200,
        cert := { m := 1219, r := 37 / 100, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (267 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (29 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (187 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (293 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (429 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (1167 / 1000) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (21 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (337 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (529 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (6 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (127 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (229 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (184 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (76 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (323 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (58 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (83 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (957 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (497 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (27 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (69 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (138 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 33134000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 47 / 2000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 51 / 500, 507 / 4000],
        ds := [4271 / 100000000, 44123 / 100000000, 38129 / 25000000, 40671 / 20000000, 13557 / 5000000, 4519 / 1250000, 482027 / 100000000, 642703 / 100000000, 428469 / 50000000, 142823 / 12500000, 1132199 / 50000000],
        B' := 5611 / 10,
        cert := { m := 1122, r := 1 / 5, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (193 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (161 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (3) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (96 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (173 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (131 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (183 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (128 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (681 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (219 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (371 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (281 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (393 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (11) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (11 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (111 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (377 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (57 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (16) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (79 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (209 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (843 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (143 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (217 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (141 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (747 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (151 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (128 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (6) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (159 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (32) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 4), .pdd (17 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 5), .pdd (361 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((11, 6), .pdd (191 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 109150000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000, 507 / 4000],
        ds := [2249 / 10000000, 3047 / 2500000, 4249 / 2500000, 11331 / 5000000, 3777 / 1250000, 1259 / 312500, 26859 / 5000000, 8953 / 1250000, 95499 / 10000000, 31833 / 2500000, 169777 / 10000000],
        B' := 21337 / 40,
        cert := { m := 1066, r := 17 / 20, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (113 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (229 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (259 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (183 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (439 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (513 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((10, 4), .pdd (781 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (142) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (213) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (286) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i9_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i9_r5 = true := by
  decide +kernel

def chain_17_P_i9_r6 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 400, 7 / 400, 57 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 3 / 40, 157 / 2000, 97 / 1000],
        ds := [4271 / 100000000, 9113 / 50000000, 9999 / 10000000, 33807 / 20000000, 225381 / 100000000, 75127 / 25000000, 200339 / 50000000, 267119 / 50000000, 356159 / 50000000, 129857 / 10000000],
        B' := 2309 / 4,
        cert := { m := 1154, r := 1 / 2, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (3 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (97 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (57 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (171 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (12 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (161 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (38 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (247 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (37 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (26 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (9 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (163 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (159 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (173 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (154 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (5 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (309 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (111 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (81 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (799 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (79 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (33 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (231 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (57 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 365090000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000, 437 / 4000],
        ds := [809 / 10000000, 6447 / 5000000, 17193 / 10000000, 917 / 400000, 30567 / 10000000, 10189 / 2500000, 27171 / 5000000, 9057 / 1250000, 96609 / 10000000, 128813 / 10000000],
        B' := 53511 / 100,
        cert := { m := 1070, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (59 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (147 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (43 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (199 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (63 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (313 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (377 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (221 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (47 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (609 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (189 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (909 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (196 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (107 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (69 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (86 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (123 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (169 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (229 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (297 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (369 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (83 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (343 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (93 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (603 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (89 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (63 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (95 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (65) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (442 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (159 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (561 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (424 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (116) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 4), .pdd (229 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (531 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (939 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((10, 7), .pdd (142) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i9_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i9_r6 = true := by
  decide +kernel

def chain_17_P_i9_r7 : WIntervalChainRat := {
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
        Rs := [1 / 306, 21 / 2000, 9 / 400, 67 / 2000, 189 / 4000, 23 / 400, 137 / 2000, 157 / 2000, 377 / 4000],
        ds := [4271 / 100000000, 2489 / 6250000, 9899 / 6250000, 29327 / 12500000, 156411 / 50000000, 52137 / 12500000, 556129 / 100000000, 370753 / 50000000, 136027 / 12500000],
        B' := 108227 / 200,
        cert := { m := 1082, r := 27 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (27 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (28 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (149 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (48 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (119 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (117 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (177 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (249 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (333 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .pdd (427 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 8), .pdd (27 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (113 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (171 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (241 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (161 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (151 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (291 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (97 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (147 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (52 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (307 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (591 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (493 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (149 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (68 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (158 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (121 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (203 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 5), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 6), .pdd (449 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 7), .pdd (52 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((9, 8), .pdd (20) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 2611000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000, 377 / 4000],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 23337 / 10000000, 7779 / 2500000, 2593 / 625000, 27659 / 5000000, 36879 / 5000000, 19669 / 2000000],
        B' := 102949 / 200,
        cert := { m := 1029, r := 49 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (83 / 100) { m := 1082, r := 0, t := 1 } 542 0 0 1),
        ((1, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (87 / 50) { m := 1082, r := 0, t := 1 } 542 0 0 1),
        ((2, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (76 / 25) { m := 1082, r := 0, t := 1 } 542 0 0 1),
        ((3, 11), .pdd (187 / 50) { m := 1082, r := 0, t := 1 } 542 0 0 1),
        ((3, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (571 / 100) { m := 1082, r := 0, t := 1 } 542 0 0 1),
        ((4, 10), .pdd (733 / 100) { m := 1082, r := 0, t := 1 } 542 0 0 1),
        ((4, 11), .pdd (451 / 50) { m := 1082, r := 0, t := 1 } 542 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((8, 5), .pdd (82 / 5) { m := 1082, r := 0, t := 1 } 542 0 0 1),
        ((8, 6), .pdd (157 / 5) { m := 1082, r := 0, t := 1 } 542 0 0 1),
        ((8, 7), .pdd (263 / 5) { m := 1082, r := 0, t := 1 } 542 0 0 1),
        ((8, 8), .pdd (393 / 5) { m := 1082, r := 0, t := 1 } 542 0 0 1),
        ((8, 9), .pdd (107) { m := 1082, r := 0, t := 1 } 542 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i9_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i9_r7 = true := by
  decide +kernel

def chain_17_P_i9_r8 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 200, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000, 323 / 4000],
        ds := [4271 / 100000000, 85719 / 100000000, 181723 / 100000000, 121149 / 50000000, 64613 / 20000000, 215377 / 50000000, 574339 / 100000000, 382893 / 50000000],
        B' := 5279 / 10,
        cert := { m := 1055, r := 4 / 5, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (111 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .pdd (157 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 10), .pdd (23 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (153 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (241 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .pdd (29 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 9), .pdd (39 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (369 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (471 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (289 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (443 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (627 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (837 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .pdd (107 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 7), .pdd (18 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (31 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (238 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (27 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (18) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (357 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (731 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (63 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (97 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (137 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 5), .pdd (251 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (677 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (139 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (239 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((8, 9), .pdd (184 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i9_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i9_r8 = true := by
  decide +kernel

def chain_17_P_i9_r9 : WIntervalChainRat := {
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
        Rs := [1 / 200, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400, 137 / 2000],
        ds := [999 / 10000000, 13251 / 10000000, 4417 / 2500000, 2403 / 1000000, 801 / 250000, 267 / 62500, 89 / 15625],
        B' := 50411 / 100,
        cert := { m := 1008, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (27 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (121 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (159 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (37 / 20) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .pdd (53 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (277 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (341 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (407 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .pdd (19 / 4) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (521 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (669 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (823 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .pdd (983 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (87 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (59 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (76 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (187 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (127 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (187 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (127 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (163 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (401 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 6), .pdd (31 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 7), .pdd (129 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 8), .pdd (38) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 9), .pdd (258 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((7, 10), .pdd (331 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i9_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i9_r9 = true := by
  decide +kernel

def chain_17_P_i9_r10 : WIntervalChainRat := {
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
        Rs := [19 / 2000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000, 23 / 400],
        ds := [3609 / 10000000, 2707 / 2500000, 437 / 250000, 973 / 400000, 4071 / 1250000, 1357 / 312500],
        B' := 2424 / 5,
        cert := { m := 969, r := 3 / 5, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (73 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 12), .pdd (153 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (339 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (152 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (697 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (196 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (25 / 2) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (147 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (84 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (233 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (283 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (333 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (191 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((6, 7), .pdd (391 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 8), .pdd (50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (609 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (358 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((6, 11), .pdd (82) { m := 1106, r := 0, t := 1 } 553 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i9_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i9_r10 = true := by
  decide +kernel

def chain_17_P_i9_r11 : WIntervalChainRat := {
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
        Rs := [9 / 1000, 19 / 1000, 113 / 4000, 3 / 80, 189 / 4000],
        ds := [3239 / 10000000, 5599 / 5000000, 437 / 250000, 973 / 400000, 33049 / 10000000],
        B' := 101549 / 200,
        cert := { m := 1015, r := 49 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (11 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 15), .pdd (61 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((1, 16), .pdd (67 / 50) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 12), .pdd (239 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 13), .pdd (27 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((2, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 10), .pdd (451 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 11), .pdd (531 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 12), .pdd (611 / 100) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((3, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 9), .pdd (224 / 25) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 10), .pdd (109 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 11), .pdd (64 / 5) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((4, 12), .dmax { m := 1073, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1073, r := 0, t := 1 }),
        ((5, 8), .pdd (16) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 9), .pdd (203 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (247 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .pdd (291 / 10) { m := 1106, r := 0, t := 1 } 553 0 0 1),
        ((5, 12), .dmax { m := 1073, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i9_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i9_r11 = true := by
  decide +kernel

private def Wlo_17_P (iv : Fin 10) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | 1 => 25 / 16
  | 2 => 7 / 4
  | 3 => 2
  | 4 => 9 / 4
  | 5 => 5 / 2
  | 6 => 11 / 4
  | 7 => 3
  | 8 => 7 / 2
  | _ => 9 / 2

private def Whi_17_P (iv : Fin 10) : ℚ :=
  match iv.1 with
  | 0 => 25 / 16
  | 1 => 7 / 4
  | 2 => 2
  | 3 => 9 / 4
  | 4 => 5 / 2
  | 5 => 11 / 4
  | 6 => 3
  | 7 => 7 / 2
  | 8 => 9 / 2
  | _ => 17 / 2

private def capsOf_17_P (iv : Fin 10) : List ℚ :=
  match iv.1 with
  | 0 => caps_17_w25_16
  | 1 => caps_17_w7_4
  | 2 => caps_17_w2_1
  | 3 => caps_17_w9_4
  | 4 => caps_17_w5_2
  | 5 => caps_17_w11_4
  | 6 => caps_17_w3_1
  | 7 => caps_17_w7_2
  | 8 => caps_17_w9_2
  | _ => caps_17_w17_2

private def chainOf_17_P (iv : Fin 10) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | 0, 0 => chain_17_P_i0_r4
  | 0, 1 => chain_17_P_i0_r5
  | 0, 2 => chain_17_P_i0_r6
  | 0, 3 => chain_17_P_i0_r7
  | 0, 4 => chain_17_P_i0_r8
  | 0, 5 => chain_17_P_i0_r9
  | 0, 6 => chain_17_P_i0_r10
  | 0, _ => chain_17_P_i0_r11
  | 1, 0 => chain_17_P_i1_r4
  | 1, 1 => chain_17_P_i1_r5
  | 1, 2 => chain_17_P_i1_r6
  | 1, 3 => chain_17_P_i1_r7
  | 1, 4 => chain_17_P_i1_r8
  | 1, 5 => chain_17_P_i1_r9
  | 1, 6 => chain_17_P_i1_r10
  | 1, _ => chain_17_P_i1_r11
  | 2, 0 => chain_17_P_i2_r4
  | 2, 1 => chain_17_P_i2_r5
  | 2, 2 => chain_17_P_i2_r6
  | 2, 3 => chain_17_P_i2_r7
  | 2, 4 => chain_17_P_i2_r8
  | 2, 5 => chain_17_P_i2_r9
  | 2, 6 => chain_17_P_i2_r10
  | 2, _ => chain_17_P_i2_r11
  | 3, 0 => chain_17_P_i3_r4
  | 3, 1 => chain_17_P_i3_r5
  | 3, 2 => chain_17_P_i3_r6
  | 3, 3 => chain_17_P_i3_r7
  | 3, 4 => chain_17_P_i3_r8
  | 3, 5 => chain_17_P_i3_r9
  | 3, 6 => chain_17_P_i3_r10
  | 3, _ => chain_17_P_i3_r11
  | 4, 0 => chain_17_P_i4_r4
  | 4, 1 => chain_17_P_i4_r5
  | 4, 2 => chain_17_P_i4_r6
  | 4, 3 => chain_17_P_i4_r7
  | 4, 4 => chain_17_P_i4_r8
  | 4, 5 => chain_17_P_i4_r9
  | 4, 6 => chain_17_P_i4_r10
  | 4, _ => chain_17_P_i4_r11
  | 5, 0 => chain_17_P_i5_r4
  | 5, 1 => chain_17_P_i5_r5
  | 5, 2 => chain_17_P_i5_r6
  | 5, 3 => chain_17_P_i5_r7
  | 5, 4 => chain_17_P_i5_r8
  | 5, 5 => chain_17_P_i5_r9
  | 5, 6 => chain_17_P_i5_r10
  | 5, _ => chain_17_P_i5_r11
  | 6, 0 => chain_17_P_i6_r4
  | 6, 1 => chain_17_P_i6_r5
  | 6, 2 => chain_17_P_i6_r6
  | 6, 3 => chain_17_P_i6_r7
  | 6, 4 => chain_17_P_i6_r8
  | 6, 5 => chain_17_P_i6_r9
  | 6, 6 => chain_17_P_i6_r10
  | 6, _ => chain_17_P_i6_r11
  | 7, 0 => chain_17_P_i7_r4
  | 7, 1 => chain_17_P_i7_r5
  | 7, 2 => chain_17_P_i7_r6
  | 7, 3 => chain_17_P_i7_r7
  | 7, 4 => chain_17_P_i7_r8
  | 7, 5 => chain_17_P_i7_r9
  | 7, 6 => chain_17_P_i7_r10
  | 7, _ => chain_17_P_i7_r11
  | 8, 0 => chain_17_P_i8_r4
  | 8, 1 => chain_17_P_i8_r5
  | 8, 2 => chain_17_P_i8_r6
  | 8, 3 => chain_17_P_i8_r7
  | 8, 4 => chain_17_P_i8_r8
  | 8, 5 => chain_17_P_i8_r9
  | 8, 6 => chain_17_P_i8_r10
  | 8, _ => chain_17_P_i8_r11
  | _, 0 => chain_17_P_i9_r4
  | _, 1 => chain_17_P_i9_r5
  | _, 2 => chain_17_P_i9_r6
  | _, 3 => chain_17_P_i9_r7
  | _, 4 => chain_17_P_i9_r8
  | _, 5 => chain_17_P_i9_r9
  | _, 6 => chain_17_P_i9_r10
  | _, _ => chain_17_P_i9_r11

private def ivList_17_P : List (Fin 10) := List.finRange 10

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = 17` (`k = 18`):**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_seventeen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_seventeen_W_P primes_seventeen_W_P
    537 0 0 1 modulus_seventeen_W_P primes_seventeen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_P.toFinset, q) = NQ_seventeen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_P_eq.symm)
  have hlog_ge : (B_tgt_seventeen_W_P : ℝ) ≤ Real.log ((12252240 * NQ_seventeen_W_P : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      12252240 * NQ_seventeen_W_P ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 17) (M := 2048)
    (by omega) hprev
    (D := 12252240) (N_Q := NQ_seventeen_W_P) (Q := primes_seventeen_W_P.toFinset) (facs := facsBase17)
    (tab := GcdShiftGen.dmaxTable 17) (Mn := StagedCells.sharpM_17)
    (B_tgt := B_tgt_seventeen_W_P) (B_prior := (some B_mid3_seventeen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_17_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_seventeen_W_P_m3 hprev hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_17_ok sharpM_17_bound_staged
    ivList_17_P Wlo_17_P Whi_17_P capsOf_17_P (fun _ => Fin 8) chainOf_17_P
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (25 / 16 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_17_P], by norm_num [Wlo_17_P]; linarith, by norm_num [Whi_17_P]; linarith⟩
    · push Not at h0
      by_cases h1 : w ≤ (7 / 4 : ℝ)
      · exact ⟨⟨1, by omega⟩, by simp [ivList_17_P], by norm_num [Wlo_17_P]; linarith, by norm_num [Whi_17_P]; linarith⟩
      · push Not at h1
        by_cases h2 : w ≤ (2 : ℝ)
        · exact ⟨⟨2, by omega⟩, by simp [ivList_17_P], by norm_num [Wlo_17_P]; linarith, by norm_num [Whi_17_P]; linarith⟩
        · push Not at h2
          by_cases h3 : w ≤ (9 / 4 : ℝ)
          · exact ⟨⟨3, by omega⟩, by simp [ivList_17_P], by norm_num [Wlo_17_P]; linarith, by norm_num [Whi_17_P]; linarith⟩
          · push Not at h3
            by_cases h4 : w ≤ (5 / 2 : ℝ)
            · exact ⟨⟨4, by omega⟩, by simp [ivList_17_P], by norm_num [Wlo_17_P]; linarith, by norm_num [Whi_17_P]; linarith⟩
            · push Not at h4
              by_cases h5 : w ≤ (11 / 4 : ℝ)
              · exact ⟨⟨5, by omega⟩, by simp [ivList_17_P], by norm_num [Wlo_17_P]; linarith, by norm_num [Whi_17_P]; linarith⟩
              · push Not at h5
                by_cases h6 : w ≤ (3 : ℝ)
                · exact ⟨⟨6, by omega⟩, by simp [ivList_17_P], by norm_num [Wlo_17_P]; linarith, by norm_num [Whi_17_P]; linarith⟩
                · push Not at h6
                  by_cases h7 : w ≤ (7 / 2 : ℝ)
                  · exact ⟨⟨7, by omega⟩, by simp [ivList_17_P], by norm_num [Wlo_17_P]; linarith, by norm_num [Whi_17_P]; linarith⟩
                  · push Not at h7
                    by_cases h8 : w ≤ (9 / 2 : ℝ)
                    · exact ⟨⟨8, by omega⟩, by simp [ivList_17_P], by norm_num [Wlo_17_P]; linarith, by norm_num [Whi_17_P]; linarith⟩
                    · push Not at h8
                      exact ⟨⟨9, by omega⟩, by simp [ivList_17_P], by norm_num [Wlo_17_P]; linarith, by norm_num [Whi_17_P]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk <;> interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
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
    · have hrcap : scCap17 r a ≤ (chainOf_17_P iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap17 4 a ≤ 253 := scCap17_P_rowCap_4 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap17 5 a ≤ 4295 := scCap17_P_rowCap_5 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap17 6 a ≤ 64416 := scCap17_P_rowCap_6 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap17 7 a ≤ 966240 := scCap17_P_rowCap_7 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap17 8 a ≤ 27163265 := scCap17_P_rowCap_8 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap17 9 a ≤ 461775501 := scCap17_P_rowCap_9 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap17 10 a ≤ 16470692177 := scCap17_P_rowCap_10 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap17 11 a ≤ 34271896307633 := scCap17_P_rowCap_11 a hra ha_le
          interval_cases ivk <;> exact hrow
      have hr_eq : (chainOf_17_P iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> interval_cases ivk <;> rfl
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
    · have hr_eq : (chainOf_17_P iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      have hDc_eq : (chainOf_17_P iv ⟨7, by omega⟩).Dcell = 34271896307633 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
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
      · rw [show chainOf_17_P ⟨0, hiv⟩ ⟨0, hck⟩ = chain_17_P_i0_r4 from rfl]; dsimp only [chain_17_P_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (4863 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨0, hiv⟩ ⟨1, hck⟩ = chain_17_P_i0_r5 from rfl]; dsimp only [chain_17_P_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1916 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨0, hiv⟩ ⟨2, hck⟩ = chain_17_P_i0_r6 from rfl]; dsimp only [chain_17_P_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨0, hiv⟩ ⟨3, hck⟩ = chain_17_P_i0_r7 from rfl]; dsimp only [chain_17_P_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨0, hiv⟩ ⟨4, hck⟩ = chain_17_P_i0_r8 from rfl]; dsimp only [chain_17_P_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨0, hiv⟩ ⟨5, hck⟩ = chain_17_P_i0_r9 from rfl]; dsimp only [chain_17_P_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨0, hiv⟩ ⟨6, hck⟩ = chain_17_P_i0_r10 from rfl]; dsimp only [chain_17_P_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (347 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨0, hiv⟩ ⟨7, hck⟩ = chain_17_P_i0_r11 from rfl]; dsimp only [chain_17_P_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (179 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_17_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_P ⟨1, hiv⟩ ⟨0, hck⟩ = chain_17_P_i1_r4 from rfl]; dsimp only [chain_17_P_i1_r4]
        exact MultiRankShapeCert.schurW (by omega) (25371 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r4_w25_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨1, hiv⟩ ⟨1, hck⟩ = chain_17_P_i1_r5 from rfl]; dsimp only [chain_17_P_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (1916 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨1, hiv⟩ ⟨2, hck⟩ = chain_17_P_i1_r6 from rfl]; dsimp only [chain_17_P_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨1, hiv⟩ ⟨3, hck⟩ = chain_17_P_i1_r7 from rfl]; dsimp only [chain_17_P_i1_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨1, hiv⟩ ⟨4, hck⟩ = chain_17_P_i1_r8 from rfl]; dsimp only [chain_17_P_i1_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨1, hiv⟩ ⟨5, hck⟩ = chain_17_P_i1_r9 from rfl]; dsimp only [chain_17_P_i1_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨1, hiv⟩ ⟨6, hck⟩ = chain_17_P_i1_r10 from rfl]; dsimp only [chain_17_P_i1_r10]
        exact MultiRankShapeCert.schurW (by omega) (1827 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w25_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨1, hiv⟩ ⟨7, hck⟩ = chain_17_P_i1_r11 from rfl]; dsimp only [chain_17_P_i1_r11]
        exact MultiRankShapeCert.schurW (by omega) (2357 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w25_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_P ⟨2, hiv⟩ ⟨0, hck⟩ = chain_17_P_i2_r4 from rfl]; dsimp only [chain_17_P_i2_r4]
        exact MultiRankShapeCert.schurW (by omega) (57313 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r4_w7_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨2, hiv⟩ ⟨1, hck⟩ = chain_17_P_i2_r5 from rfl]; dsimp only [chain_17_P_i2_r5]
        exact MultiRankShapeCert.schurW (by omega) (1916 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨2, hiv⟩ ⟨2, hck⟩ = chain_17_P_i2_r6 from rfl]; dsimp only [chain_17_P_i2_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨2, hiv⟩ ⟨3, hck⟩ = chain_17_P_i2_r7 from rfl]; dsimp only [chain_17_P_i2_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨2, hiv⟩ ⟨4, hck⟩ = chain_17_P_i2_r8 from rfl]; dsimp only [chain_17_P_i2_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨2, hiv⟩ ⟨5, hck⟩ = chain_17_P_i2_r9 from rfl]; dsimp only [chain_17_P_i2_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨2, hiv⟩ ⟨6, hck⟩ = chain_17_P_i2_r10 from rfl]; dsimp only [chain_17_P_i2_r10]
        exact MultiRankShapeCert.schurW (by omega) (1032 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w7_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨2, hiv⟩ ⟨7, hck⟩ = chain_17_P_i2_r11 from rfl]; dsimp only [chain_17_P_i2_r11]
        exact MultiRankShapeCert.schurW (by omega) (1331 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w7_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_P ⟨3, hiv⟩ ⟨0, hck⟩ = chain_17_P_i3_r4 from rfl]; dsimp only [chain_17_P_i3_r4]
        exact MultiRankShapeCert.schurW (by omega) (33183 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r4_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨3, hiv⟩ ⟨1, hck⟩ = chain_17_P_i3_r5 from rfl]; dsimp only [chain_17_P_i3_r5]
        exact MultiRankShapeCert.schurW (by omega) (42809 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r5_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨3, hiv⟩ ⟨2, hck⟩ = chain_17_P_i3_r6 from rfl]; dsimp only [chain_17_P_i3_r6]
        exact MultiRankShapeCert.schurW (by omega) (1503 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨3, hiv⟩ ⟨3, hck⟩ = chain_17_P_i3_r7 from rfl]; dsimp only [chain_17_P_i3_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨3, hiv⟩ ⟨4, hck⟩ = chain_17_P_i3_r8 from rfl]; dsimp only [chain_17_P_i3_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨3, hiv⟩ ⟨5, hck⟩ = chain_17_P_i3_r9 from rfl]; dsimp only [chain_17_P_i3_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨3, hiv⟩ ⟨6, hck⟩ = chain_17_P_i3_r10 from rfl]; dsimp only [chain_17_P_i3_r10]
        exact MultiRankShapeCert.schurW (by omega) (239 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨3, hiv⟩ ⟨7, hck⟩ = chain_17_P_i3_r11 from rfl]; dsimp only [chain_17_P_i3_r11]
        exact MultiRankShapeCert.schurW (by omega) (3083 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_P ⟨4, hiv⟩ ⟨0, hck⟩ = chain_17_P_i4_r4 from rfl]; dsimp only [chain_17_P_i4_r4]
        exact MultiRankShapeCert.schurW (by omega) (18921 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r4_w9_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨4, hiv⟩ ⟨1, hck⟩ = chain_17_P_i4_r5 from rfl]; dsimp only [chain_17_P_i4_r5]
        exact MultiRankShapeCert.schurW (by omega) (48819 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r5_w9_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨4, hiv⟩ ⟨2, hck⟩ = chain_17_P_i4_r6 from rfl]; dsimp only [chain_17_P_i4_r6]
        exact MultiRankShapeCert.schurW (by omega) (3149 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r6_w9_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨4, hiv⟩ ⟨3, hck⟩ = chain_17_P_i4_r7 from rfl]; dsimp only [chain_17_P_i4_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨4, hiv⟩ ⟨4, hck⟩ = chain_17_P_i4_r8 from rfl]; dsimp only [chain_17_P_i4_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨4, hiv⟩ ⟨5, hck⟩ = chain_17_P_i4_r9 from rfl]; dsimp only [chain_17_P_i4_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨4, hiv⟩ ⟨6, hck⟩ = chain_17_P_i4_r10 from rfl]; dsimp only [chain_17_P_i4_r10]
        exact MultiRankShapeCert.schurW (by omega) (5451 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w9_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨4, hiv⟩ ⟨7, hck⟩ = chain_17_P_i4_r11 from rfl]; dsimp only [chain_17_P_i4_r11]
        exact MultiRankShapeCert.schurW (by omega) (879 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w9_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_P ⟨5, hiv⟩ ⟨0, hck⟩ = chain_17_P_i5_r4 from rfl]; dsimp only [chain_17_P_i5_r4]
        exact MultiRankShapeCert.directW (by omega) (93209 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r4_w5_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨5, hiv⟩ ⟨1, hck⟩ = chain_17_P_i5_r5 from rfl]; dsimp only [chain_17_P_i5_r5]
        exact MultiRankShapeCert.schurW (by omega) (54977 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r5_w5_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨5, hiv⟩ ⟨2, hck⟩ = chain_17_P_i5_r6 from rfl]; dsimp only [chain_17_P_i5_r6]
        exact MultiRankShapeCert.schurW (by omega) (17731 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r6_w5_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨5, hiv⟩ ⟨3, hck⟩ = chain_17_P_i5_r7 from rfl]; dsimp only [chain_17_P_i5_r7]
        exact MultiRankShapeCert.schurW (by omega) (2347 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨5, hiv⟩ ⟨4, hck⟩ = chain_17_P_i5_r8 from rfl]; dsimp only [chain_17_P_i5_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨5, hiv⟩ ⟨5, hck⟩ = chain_17_P_i5_r9 from rfl]; dsimp only [chain_17_P_i5_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨5, hiv⟩ ⟨6, hck⟩ = chain_17_P_i5_r10 from rfl]; dsimp only [chain_17_P_i5_r10]
        exact MultiRankShapeCert.schurW (by omega) (6139 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w5_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨5, hiv⟩ ⟨7, hck⟩ = chain_17_P_i5_r11 from rfl]; dsimp only [chain_17_P_i5_r11]
        exact MultiRankShapeCert.schurW (by omega) (3959 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w5_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_P ⟨6, hiv⟩ ⟨0, hck⟩ = chain_17_P_i6_r4 from rfl]; dsimp only [chain_17_P_i6_r4]
        exact MultiRankShapeCert.directW (by omega) (2331 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r4_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨6, hiv⟩ ⟨1, hck⟩ = chain_17_P_i6_r5 from rfl]; dsimp only [chain_17_P_i6_r5]
        exact MultiRankShapeCert.schurW (by omega) (61257 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r5_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨6, hiv⟩ ⟨2, hck⟩ = chain_17_P_i6_r6 from rfl]; dsimp only [chain_17_P_i6_r6]
        exact MultiRankShapeCert.schurW (by omega) (39513 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r6_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨6, hiv⟩ ⟨3, hck⟩ = chain_17_P_i6_r7 from rfl]; dsimp only [chain_17_P_i6_r7]
        exact MultiRankShapeCert.schurW (by omega) (25487 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r7_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨6, hiv⟩ ⟨4, hck⟩ = chain_17_P_i6_r8 from rfl]; dsimp only [chain_17_P_i6_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨6, hiv⟩ ⟨5, hck⟩ = chain_17_P_i6_r9 from rfl]; dsimp only [chain_17_P_i6_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨6, hiv⟩ ⟨6, hck⟩ = chain_17_P_i6_r10 from rfl]; dsimp only [chain_17_P_i6_r10]
        exact MultiRankShapeCert.schurW (by omega) (342 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨6, hiv⟩ ⟨7, hck⟩ = chain_17_P_i6_r11 from rfl]; dsimp only [chain_17_P_i6_r11]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_P ⟨7, hiv⟩ ⟨0, hck⟩ = chain_17_P_i7_r4 from rfl]; dsimp only [chain_17_P_i7_r4]
        exact MultiRankShapeCert.directW (by omega) (7227 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r4_w3_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨7, hiv⟩ ⟨1, hck⟩ = chain_17_P_i7_r5 from rfl]; dsimp only [chain_17_P_i7_r5]
        exact MultiRankShapeCert.directW (by omega) (36171 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r5_w3_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨7, hiv⟩ ⟨2, hck⟩ = chain_17_P_i7_r6 from rfl]; dsimp only [chain_17_P_i7_r6]
        exact MultiRankShapeCert.schurW (by omega) (43627 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r6_w3_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨7, hiv⟩ ⟨3, hck⟩ = chain_17_P_i7_r7 from rfl]; dsimp only [chain_17_P_i7_r7]
        exact MultiRankShapeCert.schurW (by omega) (28141 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r7_w3_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨7, hiv⟩ ⟨4, hck⟩ = chain_17_P_i7_r8 from rfl]; dsimp only [chain_17_P_i7_r8]
        exact MultiRankShapeCert.schurW (by omega) (911 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨7, hiv⟩ ⟨5, hck⟩ = chain_17_P_i7_r9 from rfl]; dsimp only [chain_17_P_i7_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨7, hiv⟩ ⟨6, hck⟩ = chain_17_P_i7_r10 from rfl]; dsimp only [chain_17_P_i7_r10]
        exact MultiRankShapeCert.schurW (by omega) (1888 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w3_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨7, hiv⟩ ⟨7, hck⟩ = chain_17_P_i7_r11 from rfl]; dsimp only [chain_17_P_i7_r11]
        exact MultiRankShapeCert.schurW (by omega) (4871 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w3_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_P ⟨8, hiv⟩ ⟨0, hck⟩ = chain_17_P_i8_r4 from rfl]; dsimp only [chain_17_P_i8_r4]
        exact MultiRankShapeCert.directW (by omega) (10896 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r4_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨8, hiv⟩ ⟨1, hck⟩ = chain_17_P_i8_r5 from rfl]; dsimp only [chain_17_P_i8_r5]
        exact MultiRankShapeCert.directW (by omega) (21813 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r5_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨8, hiv⟩ ⟨2, hck⟩ = chain_17_P_i8_r6 from rfl]; dsimp only [chain_17_P_i8_r6]
        exact MultiRankShapeCert.directW (by omega) (54587 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r6_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨8, hiv⟩ ⟨3, hck⟩ = chain_17_P_i8_r7 from rfl]; dsimp only [chain_17_P_i8_r7]
        exact MultiRankShapeCert.schurW (by omega) (6707 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r7_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨8, hiv⟩ ⟨4, hck⟩ = chain_17_P_i8_r8 from rfl]; dsimp only [chain_17_P_i8_r8]
        exact MultiRankShapeCert.schurW (by omega) (21631 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r8_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨8, hiv⟩ ⟨5, hck⟩ = chain_17_P_i8_r9 from rfl]; dsimp only [chain_17_P_i8_r9]
        exact MultiRankShapeCert.schurW (by omega) (3519 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_seventeen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨8, hiv⟩ ⟨6, hck⟩ = chain_17_P_i8_r10 from rfl]; dsimp only [chain_17_P_i8_r10]
        exact MultiRankShapeCert.schurW (by omega) (90) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨8, hiv⟩ ⟨7, hck⟩ = chain_17_P_i8_r11 from rfl]; dsimp only [chain_17_P_i8_r11]
        exact MultiRankShapeCert.schurW (by omega) (1161 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_P ⟨9, hiv⟩ ⟨0, hck⟩ = chain_17_P_i9_r4 from rfl]; dsimp only [chain_17_P_i9_r4]
        exact MultiRankShapeCert.directW (by omega) (93581 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r4_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨9, hiv⟩ ⟨1, hck⟩ = chain_17_P_i9_r5 from rfl]; dsimp only [chain_17_P_i9_r5]
        exact MultiRankShapeCert.directW (by omega) (46837 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r5_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨9, hiv⟩ ⟨2, hck⟩ = chain_17_P_i9_r6 from rfl]; dsimp only [chain_17_P_i9_r6]
        exact MultiRankShapeCert.directW (by omega) (23441 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r6_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨9, hiv⟩ ⟨3, hck⟩ = chain_17_P_i9_r7 from rfl]; dsimp only [chain_17_P_i9_r7]
        exact MultiRankShapeCert.directW (by omega) (29331 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r7_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨9, hiv⟩ ⟨4, hck⟩ = chain_17_P_i9_r8 from rfl]; dsimp only [chain_17_P_i9_r8]
        exact MultiRankShapeCert.directW (by omega) (29359 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r8_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨9, hiv⟩ ⟨5, hck⟩ = chain_17_P_i9_r9 from rfl]; dsimp only [chain_17_P_i9_r9]
        exact MultiRankShapeCert.schurW (by omega) (18459 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r9_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨9, hiv⟩ ⟨6, hck⟩ = chain_17_P_i9_r10 from rfl]; dsimp only [chain_17_P_i9_r10]
        exact MultiRankShapeCert.schurW (by omega) (5953 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_P ⟨9, hiv⟩ ⟨7, hck⟩ = chain_17_P_i9_r11 from rfl]; dsimp only [chain_17_P_i9_r11]
        exact MultiRankShapeCert.schurW (by omega) (384 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w25_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_P, caps_17_w25_16] using hRle) (by simpa [capsOf_17_P, caps_17_w25_16] using hcap_ne) s hs
      simpa [Whi_17_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w7_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_P, caps_17_w7_4] using hRle) (by simpa [capsOf_17_P, caps_17_w7_4] using hcap_ne) s hs
      simpa [Whi_17_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w2_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_P, caps_17_w2_1] using hRle) (by simpa [capsOf_17_P, caps_17_w2_1] using hcap_ne) s hs
      simpa [Whi_17_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w9_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_P, caps_17_w9_4] using hRle) (by simpa [capsOf_17_P, caps_17_w9_4] using hcap_ne) s hs
      simpa [Whi_17_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w5_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_P, caps_17_w5_2] using hRle) (by simpa [capsOf_17_P, caps_17_w5_2] using hcap_ne) s hs
      simpa [Whi_17_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w11_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_P, caps_17_w11_4] using hRle) (by simpa [capsOf_17_P, caps_17_w11_4] using hcap_ne) s hs
      simpa [Whi_17_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w3_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_P, caps_17_w3_1] using hRle) (by simpa [capsOf_17_P, caps_17_w3_1] using hcap_ne) s hs
      simpa [Whi_17_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w7_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_P, caps_17_w7_2] using hRle) (by simpa [capsOf_17_P, caps_17_w7_2] using hcap_ne) s hs
      simpa [Whi_17_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w9_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_P, caps_17_w9_2] using hRle) (by simpa [capsOf_17_P, caps_17_w9_2] using hcap_ne) s hs
      simpa [Whi_17_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_17_w17_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_P, caps_17_w17_2] using hRle) (by simpa [capsOf_17_P, caps_17_w17_2] using hcap_ne) s hs
      simpa [Whi_17_P] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_17_P_i0_r4_ok
      · exact chain_17_P_i0_r5_ok
      · exact chain_17_P_i0_r6_ok
      · exact chain_17_P_i0_r7_ok
      · exact chain_17_P_i0_r8_ok
      · exact chain_17_P_i0_r9_ok
      · exact chain_17_P_i0_r10_ok
      · exact chain_17_P_i0_r11_ok
    · interval_cases ck
      · exact chain_17_P_i1_r4_ok
      · exact chain_17_P_i1_r5_ok
      · exact chain_17_P_i1_r6_ok
      · exact chain_17_P_i1_r7_ok
      · exact chain_17_P_i1_r8_ok
      · exact chain_17_P_i1_r9_ok
      · exact chain_17_P_i1_r10_ok
      · exact chain_17_P_i1_r11_ok
    · interval_cases ck
      · exact chain_17_P_i2_r4_ok
      · exact chain_17_P_i2_r5_ok
      · exact chain_17_P_i2_r6_ok
      · exact chain_17_P_i2_r7_ok
      · exact chain_17_P_i2_r8_ok
      · exact chain_17_P_i2_r9_ok
      · exact chain_17_P_i2_r10_ok
      · exact chain_17_P_i2_r11_ok
    · interval_cases ck
      · exact chain_17_P_i3_r4_ok
      · exact chain_17_P_i3_r5_ok
      · exact chain_17_P_i3_r6_ok
      · exact chain_17_P_i3_r7_ok
      · exact chain_17_P_i3_r8_ok
      · exact chain_17_P_i3_r9_ok
      · exact chain_17_P_i3_r10_ok
      · exact chain_17_P_i3_r11_ok
    · interval_cases ck
      · exact chain_17_P_i4_r4_ok
      · exact chain_17_P_i4_r5_ok
      · exact chain_17_P_i4_r6_ok
      · exact chain_17_P_i4_r7_ok
      · exact chain_17_P_i4_r8_ok
      · exact chain_17_P_i4_r9_ok
      · exact chain_17_P_i4_r10_ok
      · exact chain_17_P_i4_r11_ok
    · interval_cases ck
      · exact chain_17_P_i5_r4_ok
      · exact chain_17_P_i5_r5_ok
      · exact chain_17_P_i5_r6_ok
      · exact chain_17_P_i5_r7_ok
      · exact chain_17_P_i5_r8_ok
      · exact chain_17_P_i5_r9_ok
      · exact chain_17_P_i5_r10_ok
      · exact chain_17_P_i5_r11_ok
    · interval_cases ck
      · exact chain_17_P_i6_r4_ok
      · exact chain_17_P_i6_r5_ok
      · exact chain_17_P_i6_r6_ok
      · exact chain_17_P_i6_r7_ok
      · exact chain_17_P_i6_r8_ok
      · exact chain_17_P_i6_r9_ok
      · exact chain_17_P_i6_r10_ok
      · exact chain_17_P_i6_r11_ok
    · interval_cases ck
      · exact chain_17_P_i7_r4_ok
      · exact chain_17_P_i7_r5_ok
      · exact chain_17_P_i7_r6_ok
      · exact chain_17_P_i7_r7_ok
      · exact chain_17_P_i7_r8_ok
      · exact chain_17_P_i7_r9_ok
      · exact chain_17_P_i7_r10_ok
      · exact chain_17_P_i7_r11_ok
    · interval_cases ck
      · exact chain_17_P_i8_r4_ok
      · exact chain_17_P_i8_r5_ok
      · exact chain_17_P_i8_r6_ok
      · exact chain_17_P_i8_r7_ok
      · exact chain_17_P_i8_r8_ok
      · exact chain_17_P_i8_r9_ok
      · exact chain_17_P_i8_r10_ok
      · exact chain_17_P_i8_r11_ok
    · interval_cases ck
      · exact chain_17_P_i9_r4_ok
      · exact chain_17_P_i9_r5_ok
      · exact chain_17_P_i9_r6_ok
      · exact chain_17_P_i9_r7_ok
      · exact chain_17_P_i9_r8_ok
      · exact chain_17_P_i9_r9_ok
      · exact chain_17_P_i9_r10_ok
      · exact chain_17_P_i9_r11_ok

end LonelyRunner.EighteenWCerts.TrackP
