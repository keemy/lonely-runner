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
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 128,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 655.0000`
- **Track `P` (pure-kernel, zero `GenumCaps`):** `100` primes `[19..617]`, `ln(D · ∏ Q) = 555.1021 > B_tgt = 555.0800` across `1` `W`-intervals.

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
  [(19, 2000), (3, 160), (7, 250), (149, 4000), (47, 1000), (229, 4000), (137, 2000), (161, 2000), (47, 500), (437, 4000), (253, 2000), (589, 4000), (689, 4000), (41, 200), (1001, 4000), (0, 1)]
def caps_17_w17_2 : List ℚ := ratCapsToList caps_17_w17_2_pairs
theorem caps_17_w17_2_ok : checkRatCapsNat 17 128 17 2 caps_17_w17_2_pairs = true := by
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
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 17) (M := 128)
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
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_17_w17_2_ok j hj1 hjle R hR0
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

/-! ## §3  Track `P` (Pure-Kernel, Zero `GenumCaps`, `100` primes, `B_tgt = 555.0800`) -/

def B_tgt_seventeen_W_P : ℚ := 13877 / 25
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
      556 32 287 10000 modulus_seventeen_W_P = true := by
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
        Rs := [3 / 400, 3 / 200, 41 / 2000, 33 / 1000, 47 / 1000, 229 / 4000, 17 / 250, 157 / 2000, 11 / 125, 51 / 500, 51 / 500, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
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
        ((5, 8), .pdd (71000) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((5, 9), .pdd (29900) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((5, 10), .pdd (15300) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((5, 11), .pdd (9010) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((5, 12), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (484000) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((6, 8), .pdd (153000) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((6, 9), .pdd (64400) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((6, 10), .pdd (33000) { m := 1258, r := 0, t := 1 } 630 0 0 1),
        ((6, 11), .pdd (19400) { m := 1258, r := 0, t := 1 } 630 0 0 1),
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
        Rs := [3 / 400, 3 / 200, 9 / 400, 9 / 250, 47 / 1000, 229 / 4000, 137 / 2000, 157 / 2000, 47 / 500, 51 / 500, 51 / 500, 233 / 2000, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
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
        ((9, 5), .pdd (130000000) { m := 1253, r := 0, t := 1 } 627 1 45 100),
        ((9, 6), .pdd (12200000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((9, 7), .pdd (2540000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((9, 8), .pdd (831000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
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
    556 32 287 10000 modulus_seventeen_W_P primes_seventeen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_P.toFinset, q) = NQ_seventeen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_P_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 17) (M := 128)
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
      simpa [chain_17_P_m0_r0, caps_17_w17_2] using rppAllOKWRat_of_checkRatCapsNat caps_17_w17_2_ok j hj1 hjle R hR0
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
        Rs := [1 / 200, 29 / 2000, 39 / 2000, 31 / 1000, 91 / 2000, 229 / 4000, 123 / 2000, 157 / 2000, 163 / 2000, 51 / 500, 51 / 500, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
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
        ((6, 7), .pdd (72500) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 8), .pdd (29500) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 9), .pdd (15200) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 10), .pdd (9060) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((6, 11), .pdd (6020) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 5), .pdd (19200000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 6), .pdd (2790000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 7), .pdd (782000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 8), .pdd (319000) { m := 1238, r := 0, t := 1 } 619 0 0 1)
      ]
    },
    {
      lamPrev := 359260000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 3 / 200, 39 / 2000, 31 / 1000, 47 / 1000, 229 / 4000, 8 / 125, 157 / 2000, 21 / 250, 51 / 500, 51 / 500, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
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
        ((5, 8), .pdd (14700) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 9), .pdd (7500) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 10), .pdd (4450) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((5, 11), .pdd (2950) { m := 1238, r := 0, t := 1 } 619 0 0 1),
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
        Rs := [3 / 500, 3 / 200, 39 / 2000, 63 / 2000, 47 / 1000, 229 / 4000, 33 / 500, 157 / 2000, 87 / 1000, 51 / 500, 51 / 500, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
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
        Rs := [13 / 2000, 3 / 200, 1 / 50, 13 / 400, 47 / 1000, 229 / 4000, 17 / 250, 157 / 2000, 89 / 1000, 51 / 500, 51 / 500, 14 / 125, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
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
        Rs := [3 / 400, 3 / 200, 11 / 500, 71 / 2000, 47 / 1000, 229 / 4000, 137 / 2000, 157 / 2000, 47 / 500, 51 / 500, 51 / 500, 119 / 1000, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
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
        ((9, 5), .pdd (20100000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 6), .pdd (2690000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 7), .pdd (711000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((9, 8), .pdd (277000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((12, 4), .pdd (5170000000) { m := 1238, r := 0, t := 1 } 619 0 0 1),
        ((12, 5), .pdd (174000000) { m := 1238, r := 0, t := 1 } 619 0 0 1)
      ]
    },
    {
      lamPrev := 44456000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 1 / 40, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 51 / 500, 249 / 2000, 137 / 1000, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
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
        ((4, 9), .pdd (4510) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((4, 10), .pdd (2610) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((4, 11), .pdd (1680) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((4, 12), .dmax { m := 1230, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1230, r := 0, t := 1 }),
        ((8, 5), .pdd (12800000) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((8, 6), .pdd (1700000) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((8, 7), .pdd (446000) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((8, 8), .pdd (172000) { m := 1231, r := 0, t := 1 } 616 0 0 1),
        ((8, 9), .pdd (84800) { m := 1231, r := 0, t := 1 } 616 0 0 1),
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
    556 32 287 10000 modulus_seventeen_W_P primes_seventeen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_P.toFinset, q) = NQ_seventeen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_P_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 17) (M := 128)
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
      simpa [chain_17_P_m1_r0, caps_17_w17_2] using rppAllOKWRat_of_checkRatCapsNat caps_17_w17_2_ok j hj1 hjle R hR0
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
        Rs := [1 / 306, 1 / 100, 39 / 2000, 31 / 1000, 23 / 500, 229 / 4000, 63 / 1000, 157 / 2000, 167 / 2000, 51 / 500, 51 / 500, 1 / 9],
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
        ((6, 7), .pdd (38600) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 8), .pdd (17200) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (9400) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (5920) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (4100) { m := 1230, r := 0, t := 1 } 615 0 0 1),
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
        Rs := [1 / 306, 21 / 2000, 39 / 2000, 31 / 1000, 47 / 1000, 229 / 4000, 8 / 125, 157 / 2000, 17 / 200, 51 / 500, 51 / 500, 1 / 9],
        ds := [4271 / 100000000, 2489 / 6250000, 97341 / 100000000, 32447 / 25000000, 173051 / 100000000, 46147 / 20000000, 307647 / 100000000, 102549 / 25000000, 546929 / 100000000, 729239 / 100000000, 972319 / 100000000, 648213 / 50000000],
        B' := 15648 / 25,
        cert := { m := 1251, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (8310) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 9), .pdd (4530) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (2840) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (1960) { m := 1230, r := 0, t := 1 } 615 0 0 1),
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
        Rs := [1 / 306, 11 / 1000, 39 / 2000, 31 / 1000, 47 / 1000, 229 / 4000, 131 / 2000, 157 / 2000, 173 / 2000, 51 / 500, 51 / 500, 1 / 9],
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
        Rs := [1 / 306, 11 / 1000, 39 / 2000, 63 / 2000, 47 / 1000, 229 / 4000, 67 / 1000, 157 / 2000, 11 / 125, 51 / 500, 51 / 500, 223 / 2000],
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
        Rs := [1 / 306, 11 / 1000, 39 / 2000, 4 / 125, 47 / 1000, 229 / 4000, 17 / 250, 157 / 2000, 179 / 2000, 51 / 500, 51 / 500, 113 / 1000],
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
        Rs := [1 / 306, 11 / 1000, 21 / 1000, 69 / 2000, 47 / 1000, 229 / 4000, 137 / 2000, 157 / 2000, 47 / 500, 51 / 500, 51 / 500, 237 / 2000],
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
        ((9, 5), .pdd (7120000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 6), .pdd (1160000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (349000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (150000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((12, 4), .pdd (1360000000) { m := 1230, r := 0, t := 1 } 615 0 0 1),
        ((12, 5), .pdd (62800000) { m := 1230, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 11538000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 49 / 2000, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 51 / 500, 111 / 1000, 137 / 1000],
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
        ((4, 9), .pdd (2930) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((4, 10), .pdd (1770) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((4, 11), .pdd (1190) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((8, 5), .pdd (5700000) { m := 1228, r := 0, t := 1 } 615 8 115 1000),
        ((8, 6), .pdd (877000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 7), .pdd (254000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 8), .pdd (106000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 9), .pdd (55100) { m := 1228, r := 0, t := 1 } 615 0 0 1),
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
        Rs := [3 / 400, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000, 253 / 2000, 293 / 2000],
        ds := [2249 / 10000000, 11811 / 10000000, 8397 / 5000000, 2799 / 1250000, 933 / 312500, 39809 / 10000000, 53079 / 10000000, 70773 / 10000000, 18873 / 2000000, 6291 / 500000, 167761 / 10000000, 111841 / 5000000],
        B' := 2781 / 5,
        cert := { m := 1112, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 12), .pdd (73 / 2) { m := 1182, r := 0, t := 1 } 592 1 7 10),
        ((2, 13), .pdd (33) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 10), .pdd (141) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((3, 11), .pdd (111) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((3, 12), .pdd (937 / 10) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((10, 4), .pdd (2800000) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((10, 5), .pdd (412000) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((10, 6), .pdd (133000) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((10, 7), .pdd (63400) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((11, 4), .pdd (4320000) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((11, 5), .pdd (635000) { m := 1182, r := 0, t := 1 } 592 0 0 1),
        ((11, 6), .pdd (205000) { m := 1182, r := 0, t := 1 } 592 0 0 1),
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
        Rs := [9 / 2000, 3 / 250, 49 / 2000, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 51 / 500, 47 / 400],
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
        ((4, 9), .pdd (2140) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((4, 10), .pdd (1340) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((4, 11), .pdd (980) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (8910) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((5, 9), .pdd (4850) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((5, 10), .pdd (3030) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((5, 11), .pdd (2220) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 7), .pdd (43400) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((6, 8), .pdd (19100) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((6, 9), .pdd (10400) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((6, 10), .pdd (6520) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((6, 11), .pdd (4770) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((7, 6), .pdd (278000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((7, 7), .pdd (87400) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((7, 8), .pdd (38500) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((7, 9), .pdd (21000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((7, 10), .pdd (13100) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((8, 5), .pdd (3070000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((8, 6), .pdd (532000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((8, 7), .pdd (167000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((8, 8), .pdd (73800) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((8, 9), .pdd (40200) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((9, 5), .pdd (5470000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((9, 6), .pdd (949000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((9, 7), .pdd (299000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
        ((9, 8), .pdd (132000) { m := 1222, r := 0, t := 1 } 611 0 0 1),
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
        Rs := [9 / 2000, 11 / 1000, 49 / 2000, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 157 / 2000, 47 / 500, 51 / 500],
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
        ((4, 9), .pdd (2770) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((4, 10), .pdd (1800) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((4, 11), .pdd (1280) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (11200) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((5, 9), .pdd (6280) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (4070) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (2900) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 7), .pdd (56700) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((6, 8), .pdd (24100) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (13500) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (8750) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (6230) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((7, 6), .pdd (384000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (114000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (48400) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (27200) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (17600) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 6), .pdd (790000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 7), .pdd (235000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 8), .pdd (99600) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 9), .pdd (55800) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((9, 5), .pdd (8260000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((9, 6), .pdd (1310000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((9, 7), .pdd (391000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((9, 8), .pdd (166000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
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
        Rs := [9 / 2000, 3 / 250, 49 / 2000, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 157 / 2000],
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
        ((4, 9), .pdd (3360) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((4, 10), .pdd (2140) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((4, 11), .pdd (1500) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (13800) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((5, 9), .pdd (7620) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (4850) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (3390) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 7), .pdd (66000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((6, 8), .pdd (29600) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (16400) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (10400) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (7290) { m := 1229, r := 0, t := 1 } 615 0 0 1),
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
        Rs := [3 / 400, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000],
        ds := [2249 / 10000000, 11811 / 10000000, 3459 / 2000000, 6029 / 2500000, 6431 / 2000000, 21437 / 5000000, 28583 / 5000000],
        B' := 12514 / 25,
        cert := { m := 1001, r := 3 / 25, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 12), .pdd (481 / 10) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((2, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 10), .pdd (174) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((3, 11), .pdd (144) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((3, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 9), .pdd (541) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((4, 10), .pdd (421) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((4, 11), .pdd (347) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (1700) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 9), .pdd (1230) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 10), .pdd (955) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 11), .pdd (787) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 7), .pdd (5750) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 8), .pdd (3660) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 9), .pdd (2630) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 10), .pdd (2050) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 11), .pdd (1690) { m := 1183, r := 0, t := 1 } 592 0 0 1),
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
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000],
        ds := [3609 / 10000000, 10451 / 10000000, 3459 / 2000000, 1207 / 500000, 8099 / 2500000, 8639 / 2000000],
        B' := 25181 / 50,
        cert := { m := 1007, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 12), .pdd (671 / 10) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((2, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 10), .pdd (265) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((3, 11), .pdd (209) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((3, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 9), .pdd (864) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((4, 10), .pdd (639) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((4, 11), .pdd (503) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (2900) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 9), .pdd (1960) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 10), .pdd (1450) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 11), .pdd (1140) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((6, 7), .pdd (10600) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 8), .pdd (6230) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 9), .pdd (4210) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 10), .pdd (3110) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 11), .pdd (2450) { m := 1176, r := 0, t := 1 } 589 0 0 1)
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
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000],
        ds := [3609 / 10000000, 10451 / 10000000, 3459 / 2000000, 1207 / 500000, 16427 / 5000000],
        B' := 52589 / 100,
        cert := { m := 1051, r := 39 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 12), .pdd (145) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((2, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 10), .pdd (685) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((3, 11), .pdd (490) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((3, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 9), .pdd (2520) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((4, 10), .pdd (1650) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((4, 11), .pdd (1180) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((4, 12), .dmax { m := 1156, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1156, r := 0, t := 1 }),
        ((5, 8), .pdd (9890) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((5, 9), .pdd (5720) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((5, 10), .pdd (3750) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((5, 11), .pdd (2680) { m := 1200, r := 0, t := 1 } 601 0 0 1),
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
    556 32 287 10000 modulus_seventeen_W_P primes_seventeen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_P.toFinset, q) = NQ_seventeen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_P_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 17) (M := 128)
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
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_17_w17_2_ok j hj1 hjle R hR0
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

def B_mid3_seventeen_W_P : ℚ := 556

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
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 10), .pdd (1813 / 100) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (99 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (109 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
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
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 12), .pdd (23 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (63 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 10), .pdd (221 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (231 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (123 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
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
        Rs := [1 / 306, 9 / 1000, 41 / 2000, 17 / 500, 47 / 1000, 229 / 4000, 137 / 2000, 157 / 2000, 47 / 500, 51 / 500, 109 / 1000, 137 / 1000],
        ds := [4271 / 100000000, 9 / 32000, 12771 / 10000000, 4257 / 2500000, 1419 / 625000, 473 / 156250, 403627 / 100000000, 53817 / 10000000, 717561 / 100000000, 239187 / 25000000, 79729 / 6250000, 688731 / 25000000],
        B' := 6017 / 10,
        cert := { m := 1203, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (193 / 25) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 11), .pdd (137 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (71 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (153 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (132 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (267 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (271 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (281 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 8), .pdd (262 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (263 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (533 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (541 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .pdd (561 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 7), .pdd (114) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (113) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (113) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (115) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (116) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 6), .pdd (240) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 7), .pdd (229) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 8), .pdd (227) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 9), .pdd (228) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 10), .pdd (231) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 5), .pdd (933) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 6), .pdd (821) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 7), .pdd (784) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 8), .pdd (775) { m := 1156, r := 0, t := 1 } 578 0 0 1),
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
        Rs := [1 / 306, 3 / 200, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000, 253 / 2000, 137 / 1000],
        ds := [4271 / 100000000, 85719 / 100000000, 147529 / 100000000, 98353 / 50000000, 10491 / 4000000, 349701 / 100000000, 466269 / 100000000, 621693 / 100000000, 33157 / 4000000, 552617 / 50000000, 736823 / 50000000, 982431 / 50000000],
        B' := 29203 / 50,
        cert := { m := 1168, r := 3 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (997 / 100) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 14), .pdd (51 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 10), .pdd (118 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 11), .pdd (111 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (43 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (219 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (311 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (571 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (107 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (519 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((8, 5), .pdd (3090) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 6), .pdd (2020) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 7), .pdd (1560) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 8), .pdd (1320) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 9), .pdd (1170) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 4), .pdd (20000) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 5), .pdd (9140) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 6), .pdd (5980) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 7), .pdd (4620) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 4), .pdd (30900) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 5), .pdd (14100) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 6), .pdd (9230) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    },
    {
      lamPrev := 337650000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000, 253 / 2000, 589 / 4000],
        ds := [809 / 10000000, 6357 / 5000000, 2119 / 1250000, 22603 / 10000000, 15069 / 5000000, 5023 / 1250000, 53579 / 10000000, 71439 / 10000000, 95253 / 10000000, 25401 / 2000000, 8467 / 500000, 227189 / 10000000],
        B' := 28171 / 50,
        cert := { m := 1126, r := 21 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 12), .pdd (14) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 13), .pdd (137 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((12, 3), .pdd (1610000) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((12, 4), .pdd (200000) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((12, 5), .pdd (67000) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    },
    {
      lamPrev := 29755000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000, 253 / 2000, 589 / 4000],
        ds := [3609 / 10000000, 10451 / 10000000, 8469 / 5000000, 2823 / 1250000, 941 / 312500, 803 / 200000, 26767 / 5000000, 71379 / 10000000, 23793 / 2500000, 7931 / 625000, 33839 / 2000000, 227189 / 10000000],
        B' := 13811 / 25,
        cert := { m := 1104, r := 22 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (27 / 10) { m := 1126, r := 0, t := 1 } 564 0 0 1),
        ((1, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 })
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
        Rs := [1 / 306, 17 / 2000, 39 / 2000, 31 / 1000, 47 / 1000, 229 / 4000, 27 / 400, 157 / 2000, 93 / 1000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 197 / 800000, 55909 / 50000000, 149091 / 100000000, 198789 / 100000000, 265053 / 100000000, 70681 / 20000000, 471207 / 100000000, 157069 / 25000000, 418851 / 50000000, 139617 / 12500000],
        B' := 15214 / 25,
        cert := { m := 1217, r := 3 / 25, t := 2 }
      },
      closures := [
        ((2, 14), .pdd (773 / 100) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 12), .pdd (143 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (31 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 10), .pdd (128 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (281 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (153 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 8), .pdd (211 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (87 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (449 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (493 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .pdd (537 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 7), .pdd (891 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (454 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (467 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (193 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (106) { m := 1156, r := 0, t := 1 } 578 0 0 1),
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
        Rs := [1 / 306, 29 / 2000, 27 / 1000, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000, 253 / 2000],
        ds := [4271 / 100000000, 3991 / 5000000, 85457 / 50000000, 113943 / 50000000, 303849 / 100000000, 101283 / 25000000, 540177 / 100000000, 180059 / 25000000, 192063 / 20000000, 1280421 / 100000000, 426807 / 25000000],
        B' := 56611 / 100,
        cert := { m := 1132, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (222 / 25) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 14), .pdd (183 / 20) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 10), .pdd (91 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 11), .pdd (187 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (96 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (197 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (223 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (423 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (217 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (223 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((7, 6), .pdd (640) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 7), .pdd (531) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 8), .pdd (473) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 9), .pdd (438) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 10), .pdd (416) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 5), .pdd (1690) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 6), .pdd (1230) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 7), .pdd (1020) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 8), .pdd (905) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 9), .pdd (838) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 5), .pdd (3020) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 6), .pdd (2190) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 7), .pdd (1810) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 8), .pdd (1620) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 4), .pdd (9470) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 5), .pdd (5010) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 6), .pdd (3630) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 7), .pdd (3010) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 4), .pdd (14600) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 5), .pdd (7730) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((11, 6), .pdd (5600) { m := 1156, r := 0, t := 1 } 578 0 0 1)
      ]
    },
    {
      lamPrev := 32174000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000, 253 / 2000],
        ds := [3609 / 10000000, 10451 / 10000000, 8469 / 5000000, 2823 / 1250000, 941 / 312500, 803 / 200000, 26767 / 5000000, 71379 / 10000000, 23793 / 2500000, 7931 / 625000, 33839 / 2000000],
        B' := 13659 / 25,
        cert := { m := 1092, r := 18 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (161 / 50) { m := 1132, r := 0, t := 1 } 567 0 0 1),
        ((1, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 12), .pdd (87 / 10) { m := 1132, r := 0, t := 1 } 567 0 0 1),
        ((2, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 10), .pdd (217 / 10) { m := 1132, r := 0, t := 1 } 567 0 0 1),
        ((3, 11), .pdd (219 / 10) { m := 1132, r := 0, t := 1 } 567 0 0 1),
        ((3, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 })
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
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 10), .pdd (37 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (213 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (121 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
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
        Rs := [1 / 306, 3 / 200, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000],
        ds := [4271 / 100000000, 85719 / 100000000, 21711 / 12500000, 46317 / 20000000, 308781 / 100000000, 411709 / 100000000, 274473 / 50000000, 91491 / 12500000, 30497 / 3125000, 650603 / 50000000],
        B' := 55489 / 100,
        cert := { m := 1109, r := 39 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (21 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 14), .pdd (107 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 10), .pdd (112 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 11), .pdd (45 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (227 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (273 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (271 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (543 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (274 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 8), .pdd (128) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (124) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (123) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (123) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 7), .pdd (317) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (275) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (266) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (264) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (265) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 6), .pdd (792) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 7), .pdd (638) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 8), .pdd (555) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 9), .pdd (536) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 10), .pdd (532) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 5), .pdd (2190) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 6), .pdd (1520) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 7), .pdd (1220) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 8), .pdd (1060) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 9), .pdd (1030) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 5), .pdd (3910) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 6), .pdd (2710) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 7), .pdd (2180) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((9, 8), .pdd (1900) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 4), .pdd (13000) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 5), .pdd (6480) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 6), .pdd (4490) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((10, 7), .pdd (3620) { m := 1156, r := 0, t := 1 } 578 0 0 1)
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
        Rs := [1 / 306, 1 / 100, 41 / 2000, 31 / 1000, 47 / 1000, 229 / 4000, 31 / 500, 157 / 2000, 43 / 500],
        ds := [4271 / 100000000, 8931 / 25000000, 128087 / 100000000, 201357 / 100000000, 268477 / 100000000, 35797 / 10000000, 238647 / 50000000, 636393 / 100000000, 212131 / 25000000],
        B' := 56027 / 100,
        cert := { m := 1120, r := 27 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (749 / 100) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 11), .pdd (139 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (15) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (16) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 10), .pdd (287 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (156 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (337 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 8), .pdd (83 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (459 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (252 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (547 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .pdd (59) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 7), .pdd (799 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (446 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (987 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (108) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (118) { m := 1156, r := 0, t := 1 } 578 0 0 1),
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
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500],
        ds := [3609 / 10000000, 10451 / 10000000, 3459 / 2000000, 23241 / 10000000, 30989 / 10000000, 41319 / 10000000, 13773 / 2500000, 73457 / 10000000, 97943 / 10000000],
        B' := 52313 / 100,
        cert := { m := 1046, r := 13 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (131 / 50) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((1, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 12), .pdd (681 / 100) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((2, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 10), .pdd (16) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((3, 11), .pdd (84 / 5) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((3, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (369 / 10) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((4, 10), .pdd (387 / 10) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((4, 11), .pdd (81 / 2) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((7, 6), .pdd (313) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((7, 7), .pdd (325) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((7, 8), .pdd (344) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((7, 9), .pdd (362) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((7, 10), .pdd (380) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((8, 5), .pdd (640) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((8, 6), .pdd (600) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((8, 7), .pdd (623) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((8, 8), .pdd (659) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((8, 9), .pdd (694) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((9, 5), .pdd (1140) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((9, 6), .pdd (1070) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((9, 7), .pdd (1110) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((9, 8), .pdd (1180) { m := 1120, r := 0, t := 1 } 561 0 0 1)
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
        Rs := [1 / 306, 7 / 500, 13 / 500, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000],
        ds := [4271 / 100000000, 1853 / 2500000, 181397 / 100000000, 241863 / 100000000, 64497 / 20000000, 21499 / 5000000, 573307 / 100000000, 76441 / 10000000],
        B' := 13332 / 25,
        cert := { m := 1066, r := 14 / 25, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (883 / 100) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 14), .pdd (228 / 25) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 10), .pdd (91 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 11), .pdd (94 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (193 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .pdd (199 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (199 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (407 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (419 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .pdd (216 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 8), .pdd (443 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (901 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (462 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (95) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 7), .pdd (190) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (190) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (194) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (198) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (204) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 6), .pdd (395) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 7), .pdd (383) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 8), .pdd (384) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 9), .pdd (390) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((7, 10), .pdd (400) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 5), .pdd (846) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 6), .pdd (757) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 7), .pdd (734) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 8), .pdd (735) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((8, 9), .pdd (747) { m := 1156, r := 0, t := 1 } 578 0 0 1)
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
        Rs := [9 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000],
        ds := [809 / 10000000, 13091 / 10000000, 3491 / 2000000, 6029 / 2500000, 6431 / 2000000, 21437 / 5000000, 28583 / 5000000],
        B' := 50829 / 100,
        cert := { m := 1016, r := 29 / 50, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 12), .pdd (73 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 13), .pdd (71 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 10), .pdd (204 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 11), .pdd (387 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (373 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (106) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (197 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (187 / 2) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 8), .pdd (267) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (240) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (223) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (212) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 7), .pdd (672) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (574) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (517) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (480) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (456) { m := 1156, r := 0, t := 1 } 578 0 0 1),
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
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000],
        ds := [3609 / 10000000, 10451 / 10000000, 3459 / 2000000, 1207 / 500000, 8099 / 2500000, 8639 / 2000000],
        B' := 25181 / 50,
        cert := { m := 1007, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (429 / 50) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((1, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 12), .pdd (139 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 10), .pdd (446 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 11), .pdd (393 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (253) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (215) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (190) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 8), .pdd (713) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (574) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (488) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (430) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((6, 7), .pdd (2060) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 8), .pdd (1530) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 9), .pdd (1230) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 10), .pdd (1050) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((6, 11), .pdd (925) { m := 1156, r := 0, t := 1 } 578 0 0 1)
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
        Rs := [1 / 125, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000],
        ds := [2559 / 10000000, 11501 / 10000000, 3459 / 2000000, 1207 / 500000, 16427 / 5000000],
        B' := 528,
        cert := { m := 1056, r := 0, t := 1 }
      },
      closures := [
        ((1, 14), .pdd (149 / 20) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((1, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 12), .pdd (109 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 13), .pdd (103 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((2, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 10), .pdd (332 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 11), .pdd (301 / 5) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 12), .pdd (559 / 10) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((3, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 9), .pdd (182) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 10), .pdd (160) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 11), .pdd (145) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((4, 12), .dmax { m := 1112, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1112, r := 0, t := 1 }),
        ((5, 8), .pdd (492) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 9), .pdd (413) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 10), .pdd (363) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 11), .pdd (330) { m := 1156, r := 0, t := 1 } 578 0 0 1),
        ((5, 12), .dmax { m := 1112, r := 0, t := 1 })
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
    556 32 287 10000 modulus_seventeen_W_P primes_seventeen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_P.toFinset, q) = NQ_seventeen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_P_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 17) (M := 128)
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
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_17_w17_2_ok j hj1 hjle R hR0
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

def chain_17_P_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 2924680 / 4863,
  Dcell := 253,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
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
        Rs := [1 / 306, 1 / 144, 1 / 80, 9 / 400, 31 / 1000, 83 / 2000, 99 / 2000, 123 / 2000, 19 / 250, 157 / 2000, 183 / 2000, 1 / 9],
        ds := [4271 / 100000000, 1877 / 12500000, 8641 / 20000000, 121857 / 100000000, 162477 / 100000000, 216637 / 100000000, 5777 / 2000000, 192567 / 50000000, 513513 / 100000000, 171171 / 25000000, 57057 / 6250000, 397303 / 25000000],
        B' := 64367 / 100,
        cert := { m := 1287, r := 17 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (71 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 14), .pdd (189 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (31 / 20) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (54 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .pdd (149 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (123 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (179 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .pdd (5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (9 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (159 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (251 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (731 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (99 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (409 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (721 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (57 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (91 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (751 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (66 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (229 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (597 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (123 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (619 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (161 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 5), .pdd (111 / 40) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 6), .pdd (52 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 375140000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 7 / 400, 31 / 1000, 39 / 1000, 101 / 2000, 123 / 2000, 157 / 2000, 81 / 1000, 51 / 500, 51 / 500, 57 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 9999 / 10000000, 68669 / 50000000, 91559 / 50000000, 122079 / 50000000, 65109 / 20000000, 434061 / 100000000, 578749 / 100000000, 385833 / 50000000, 1028889 / 100000000, 1371853 / 100000000],
        B' := 62801 / 100,
        cert := { m := 1256, r := 1 / 50, t := 2 }
      },
      closures := [
        ((2, 15), .pdd (137 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (37 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .pdd (97 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 10), .pdd (161 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (54 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (283 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .pdd (37 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (68 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (39 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (263 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .pdd (687 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 7), .pdd (99 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (351 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (549 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (197 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (53 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (4) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (707 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (111 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (159 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 6), .pdd (297 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (631 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (56 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (35 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 5), .pdd (14 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (79 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (84 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (148 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 5), .pdd (37 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (52 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (221 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 5), .pdd (103 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 6), .pdd (29) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((12, 4), .pdd (79 / 20) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((12, 5), .pdd (91 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 59429000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 19 / 2000, 43 / 2000, 9 / 250, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 51 / 500, 63 / 500, 137 / 1000],
        ds := [4271 / 100000000, 1989 / 6250000, 74301 / 50000000, 24767 / 12500000, 132091 / 50000000, 352243 / 100000000, 234829 / 50000000, 626211 / 100000000, 834949 / 100000000, 556633 / 50000000, 296871 / 20000000, 98957 / 5000000],
        B' := 118373 / 200,
        cert := { m := 1183, r := 73 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (139 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 15), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 11), .pdd (301 / 200) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (189 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .pdd (239 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 9), .pdd (167 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (9 / 4) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (289 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (181 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((5, 8), .pdd (249 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (361 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (487 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (156 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .pdd (783 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 7), .pdd (333 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (107 / 20) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (31 / 4) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (21 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (67 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 6), .pdd (361 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (168 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (54 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (78 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (211 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 5), .pdd (147 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 6), .pdd (691 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (129 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (103 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (299 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 5), .pdd (131 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (123 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (23) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (184 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 4), .pdd (779 / 200) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 5), .pdd (68 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 6), .pdd (32) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((12, 4), .pdd (359 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((12, 5), .pdd (251 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 845920000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000, 253 / 2000, 589 / 4000],
        ds := [809 / 10000000, 6357 / 5000000, 2119 / 1250000, 22603 / 10000000, 15069 / 5000000, 5023 / 1250000, 53579 / 10000000, 71439 / 10000000, 95253 / 10000000, 25401 / 2000000, 8467 / 500000, 227189 / 10000000],
        B' := 112683 / 200,
        cert := { m := 1126, r := 83 / 100, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1110, r := 0, t := 1 }),
        ((2, 12), .pdd (8 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 13), .pdd (187 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 14), .pdd (107 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 15), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 10), .pdd (63 / 20) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 11), .pdd (18 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (41 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 9), .pdd (649 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (761 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (869 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((10, 4), .pdd (294 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 5), .pdd (109) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (168) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (232) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 4), .pdd (453 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 5), .pdd (168) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 6), .pdd (260) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((12, 3), .pdd (389 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((12, 4), .pdd (125) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((12, 5), .pdd (233) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 29755000000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000, 253 / 2000, 589 / 4000],
        ds := [3609 / 10000000, 10451 / 10000000, 8469 / 5000000, 2823 / 1250000, 941 / 312500, 803 / 200000, 26767 / 5000000, 71379 / 10000000, 23793 / 2500000, 7931 / 625000, 33839 / 2000000, 227189 / 10000000],
        B' := 110487 / 200,
        cert := { m := 1104, r := 87 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (31 / 20) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((1, 15), .dmax { m := 1110, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1110, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i0_r4_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i0_r4 = true := by
  decide +kernel

def chain_17_P_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 6206275 / 479,
  Dcell := 4295,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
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
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 17 / 500, 47 / 1000, 111 / 2000, 123 / 2000, 157 / 2000, 157 / 2000, 203 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 827917 / 50000000],
        B' := 25011 / 40,
        cert := { m := 1250, r := 11 / 20, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (151 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 14), .pdd (197 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (44 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (251 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .pdd (17 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (167 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (129 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (98 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .pdd (559 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (9 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (77 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (119 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (181 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (201 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (4) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (343 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (53 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (49 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (973 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (167 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (73 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (29 / 4) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (72 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (35 / 4) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (217 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 5), .pdd (141 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 6), .pdd (99 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 33948000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 47 / 2000, 37 / 1000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 51 / 500, 253 / 2000],
        ds := [4271 / 100000000, 44123 / 100000000, 38129 / 25000000, 40671 / 20000000, 13557 / 5000000, 4519 / 1250000, 482027 / 100000000, 642703 / 100000000, 428469 / 50000000, 142823 / 12500000, 559769 / 25000000],
        B' := 28829 / 50,
        cert := { m := 1153, r := 4 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (7 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 15), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 11), .pdd (151 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (49 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .pdd (49 / 20) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 9), .pdd (167 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (9 / 4) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (153 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (397 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((5, 8), .pdd (13 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (15 / 4) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (101 / 20) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (687 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1110, r := 1 / 10, t := 2 }),
        ((6, 7), .pdd (351 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (559 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (807 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (109 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (74 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 6), .pdd (383 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (707 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (113 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (163 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (219 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 5), .pdd (79 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 6), .pdd (367 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (27 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (108 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (311 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 5), .pdd (563 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (131 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (121 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (77 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 5), .pdd (119 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (138 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (51) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 4), .pdd (21 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 5), .pdd (72 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((11, 6), .pdd (67 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 110380000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000, 253 / 2000],
        ds := [2249 / 10000000, 11811 / 10000000, 8469 / 5000000, 2823 / 1250000, 941 / 312500, 803 / 200000, 26767 / 5000000, 71379 / 10000000, 23793 / 2500000, 7931 / 625000, 33839 / 2000000],
        B' := 27467 / 50,
        cert := { m := 1098, r := 17 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (139 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((1, 16), .dmax { m := 1110, r := 0, t := 1 }),
        ((2, 12), .pdd (263 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 13), .pdd (59 / 20) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 10), .pdd (127 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 11), .pdd (591 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (673 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 9), .pdd (11) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (123 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (143 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((10, 4), .pdd (193) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 5), .pdd (282) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (372) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (457) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i0_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i0_r5 = true := by
  decide +kernel

def chain_17_P_i0_r6 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 400, 7 / 400, 57 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 37 / 500, 157 / 2000, 191 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 9999 / 10000000, 33807 / 20000000, 225381 / 100000000, 75127 / 25000000, 200339 / 50000000, 267119 / 50000000, 356159 / 50000000, 1183081 / 100000000],
        B' := 117921 / 200,
        cert := { m := 1179, r := 21 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (27 / 20) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (73 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .pdd (191 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 10), .pdd (79 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (229 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (313 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((5, 9), .pdd (217 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (341 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (247 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .pdd (677 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (271 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (467 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (183 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (53 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (277 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (257 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (221 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (139 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 6), .pdd (229 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (129 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (239 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (33 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (57 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (64 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (119 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 5), .pdd (279 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (429 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (193 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    },
    {
      lamPrev := 400730000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000],
        ds := [809 / 10000000, 6447 / 5000000, 17193 / 10000000, 917 / 400000, 30567 / 10000000, 10189 / 2500000, 27171 / 5000000, 9057 / 1250000, 96609 / 10000000, 128813 / 10000000],
        B' := 21867 / 40,
        cert := { m := 1093, r := 7 / 20, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1110, r := 0, t := 1 }),
        ((2, 12), .pdd (189 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 13), .pdd (217 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 10), .pdd (171 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 11), .pdd (103 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (121 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 9), .pdd (33 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (33 / 4) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (199 / 20) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((5, 8), .pdd (23 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (15) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (187 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (113 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1110, r := 0, t := 1 }),
        ((6, 7), .pdd (96 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (124 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (321 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (201 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (97 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 6), .pdd (139 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (387 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (249 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (647 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (81) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 5), .pdd (341 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 6), .pdd (533 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (741 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (191 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (124) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 5), .pdd (304 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (951 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (132) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (170) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 4), .pdd (533 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 5), .pdd (101) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 6), .pdd (158) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((10, 7), .pdd (219) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i0_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i0_r6 = true := by
  decide +kernel

def chain_17_P_i0_r7 : WIntervalChainRat := {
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
        Rs := [1 / 306, 21 / 2000, 11 / 500, 67 / 2000, 47 / 1000, 229 / 4000, 137 / 2000, 157 / 2000, 47 / 500],
        ds := [4271 / 100000000, 2489 / 6250000, 29897 / 20000000, 235539 / 100000000, 78513 / 25000000, 418737 / 100000000, 558317 / 100000000, 744423 / 100000000, 1069393 / 100000000],
        B' := 109879 / 200,
        cert := { m := 1098, r := 79 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (139 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 15), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 11), .pdd (153 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (199 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .pdd (5 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 9), .pdd (167 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (61 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (333 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (433 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((5, 8), .pdd (103 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (327 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (119 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (13 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .pdd (847 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 7), .pdd (49 / 20) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (221 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (351 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (51 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (14) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 6), .pdd (233 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (247 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (89 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (141 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (103 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 6), .pdd (479 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (51 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (183 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (291 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 5), .pdd (311 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 6), .pdd (797 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 7), .pdd (169 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((9, 8), .pdd (152 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i0_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i0_r7 = true := by
  decide +kernel

def chain_17_P_i0_r8 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 200, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000],
        ds := [4271 / 100000000, 85719 / 100000000, 2257 / 1250000, 240747 / 100000000, 320997 / 100000000, 106999 / 25000000, 285331 / 50000000, 760883 / 100000000],
        B' := 13307 / 25,
        cert := { m := 1064, r := 14 / 25, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (141 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 14), .pdd (167 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 15), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 10), .pdd (159 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 11), .pdd (103 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (257 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .pdd (31 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 9), .pdd (283 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (77 / 20) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (249 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .pdd (619 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((5, 8), .pdd (439 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (641 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (873 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (113 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1110, r := 0, t := 1 }),
        ((6, 7), .pdd (146 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (943 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (69 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (94 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (243 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 6), .pdd (157 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (59 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (19) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (139 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (189 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 5), .pdd (127 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 6), .pdd (12) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 7), .pdd (45 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 8), .pdd (182 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((8, 9), .pdd (266 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i0_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i0_r8 = true := by
  decide +kernel

def chain_17_P_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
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
        Rs := [9 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000],
        ds := [809 / 10000000, 13091 / 10000000, 3491 / 2000000, 6029 / 2500000, 6431 / 2000000, 21437 / 5000000, 28583 / 5000000],
        B' := 50829 / 100,
        cert := { m := 1016, r := 29 / 50, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1110, r := 0, t := 1 }),
        ((2, 12), .pdd (209 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 13), .pdd (239 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 10), .pdd (193 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 11), .pdd (23 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (107 / 20) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 9), .pdd (377 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (931 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (111 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((5, 8), .pdd (66 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (171 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (211 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (126 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1110, r := 0, t := 1 }),
        ((6, 7), .pdd (103 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (142 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (184 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (227 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (541 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 6), .pdd (273 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 7), .pdd (83 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 8), .pdd (573 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 9), .pdd (74) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((7, 10), .pdd (457 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i0_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i0_r9 = true := by
  decide +kernel

def chain_17_P_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 476003003915300 / 347,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 17 / 2,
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
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000],
        ds := [3609 / 10000000, 10451 / 10000000, 3459 / 2000000, 1207 / 500000, 8099 / 2500000, 8639 / 2000000],
        B' := 100723 / 200,
        cert := { m := 1007, r := 23 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (167 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((1, 15), .dmax { m := 1110, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1110, r := 0, t := 1 }),
        ((2, 12), .pdd (201 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 10), .pdd (847 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 11), .pdd (941 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 9), .pdd (181 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (102 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (227 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((5, 8), .pdd (177 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (41) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (232 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (103 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1110, r := 0, t := 1 }),
        ((6, 7), .pdd (317 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 8), .pdd (76) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 9), .pdd (881 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 10), .pdd (498 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((6, 11), .pdd (111) { m := 1112, r := 0, t := 1 } 556 0 0 1)
      ]
    }
  ]
}

theorem chain_17_P_i0_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i0_r10 = true := by
  decide +kernel

def chain_17_P_i0_r11 : WIntervalChainRat := {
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
        Rs := [9 / 1000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000],
        ds := [3239 / 10000000, 10821 / 10000000, 3459 / 2000000, 1207 / 500000, 16427 / 5000000],
        B' := 52651 / 100,
        cert := { m := 1053, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 14), .pdd (69 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((1, 15), .pdd (3 / 2) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((1, 16), .dmax { m := 1110, r := 0, t := 1 }),
        ((2, 12), .pdd (157 / 50) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 13), .pdd (347 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((2, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 10), .pdd (157 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 11), .pdd (717 / 100) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 12), .pdd (201 / 25) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((3, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 9), .pdd (13) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 10), .pdd (76 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 11), .pdd (173 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((4, 12), .dmax { m := 1110, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1110, r := 0, t := 1 }),
        ((5, 8), .pdd (122 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 9), .pdd (147 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 10), .pdd (172 / 5) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 11), .pdd (393 / 10) { m := 1112, r := 0, t := 1 } 556 0 0 1),
        ((5, 12), .dmax { m := 1110, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_P_i0_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_P facsBase17
      B_tgt_seventeen_W_P (some B_mid3_seventeen_W_P) caps_17_w17_2 chain_17_P_i0_r11 = true := by
  decide +kernel

private def Wlo_17_P (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_17_P (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 17 / 2

private def capsOf_17_P (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_17_w17_2

private def chainOf_17_P (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_17_P_i0_r4
  | _, 1 => chain_17_P_i0_r5
  | _, 2 => chain_17_P_i0_r6
  | _, 3 => chain_17_P_i0_r7
  | _, 4 => chain_17_P_i0_r8
  | _, 5 => chain_17_P_i0_r9
  | _, 6 => chain_17_P_i0_r10
  | _, _ => chain_17_P_i0_r11

private def ivList_17_P : List (Fin 1) := List.finRange 1

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = 17` (`k = 18`):**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_seventeen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_seventeen_W_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_seventeen_W_P primes_seventeen_W_P
    556 32 287 10000 modulus_seventeen_W_P primes_seventeen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_P.toFinset, q) = NQ_seventeen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_P_eq.symm)
  have hlog_ge : (B_tgt_seventeen_W_P : ℝ) ≤ Real.log ((12252240 * NQ_seventeen_W_P : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      12252240 * NQ_seventeen_W_P ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 17) (M := 128)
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
    exact ⟨⟨0, by omega⟩, by simp [ivList_17_P], by norm_num [Wlo_17_P]; linarith, by norm_num [Whi_17_P]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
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
      have hr_eq : (chainOf_17_P iv ⟨r - 4, by omega⟩).r = r := by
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
    · have hr_eq : (chainOf_17_P iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_17_P iv ⟨7, by omega⟩).Dcell = 34271896307633 := by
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
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_17_w17_2_ok j hj1 hjle R hR0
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

end LonelyRunner.EighteenWCerts.TrackP
