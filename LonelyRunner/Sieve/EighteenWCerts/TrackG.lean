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
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 128,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 655.0000`
- **Track `G` (parameterized on `GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17`):** `97` primes `[19..593]`, `ln(D · ∏ Q) = 534.5338 > B_tgt = 534.5100` across `3` `W`-intervals.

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

/-! ## §4  Track `G` (`GenumCaps.HasRelationCellCaps 17 GenumCaps.genumCaps17`, `97` primes, `B_tgt = 534.5100`) -/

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

def B_tgt_seventeen_W_G : ℚ := 53451 / 100
def primes_seventeen_W_G : List ℕ := [
  19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
  457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 547, 557, 571, 577, 587,
  593
]
def NQ_seventeen_W_G : ℕ := 1139837481029377065545648093607817233745225798074861799287258873761492444772127192268730058233668169427539014571678290859210316492030336674022169852715034720163340578136224810689150603153507895076277485546898501235319337213919
def modulus_seventeen_W_G : ℕ := 13965562378567374857561011398425442623982605332204744731699324663455508191534847670202625168692878492186870615895699622396851008136313772210921390356229256999774087965063779074518038585981535572369370059517131692775428996185866928560

theorem primes_seventeen_W_G_primeCert_ok :
    StagedCells.checkPrimeCert 12252240 B_tgt_seventeen_W_G primes_seventeen_W_G
      535 8 61 1000 modulus_seventeen_W_G = true := by
  decide +kernel

private theorem mod_seventeen_W_G_eq : 12252240 * NQ_seventeen_W_G = modulus_seventeen_W_G := by
  decide +kernel

def B_mid0_seventeen_W_G : ℚ := 656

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
        Rs := [9 / 2000, 11 / 1000, 39 / 2000, 39 / 2000, 11 / 500, 31 / 1000, 39 / 1000, 91 / 2000, 1 / 18, 5 / 72, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [809 / 10000000, 2861 / 10000000, 763 / 2000000, 5087 / 10000000, 6783 / 10000000, 1929 / 1250000, 643 / 312500, 5487 / 2000000, 20321 / 5000000, 69437 / 10000000, 2239 / 200000, 37789 / 2000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 67279 / 100,
        cert := { m := 1345, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1312, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1312, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1312, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1312, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1312, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1312, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1312, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1312, r := 0, t := 1 }),
        ((5, 11), .pdd (4960000) { m := 1370, r := 0, t := 1 } 686 1 8 10),
        ((5, 12), .dmax { m := 1312, r := 0, t := 1 }),
        ((6, 10), .pdd (30300000) { m := 1370, r := 0, t := 1 } 686 0 0 1),
        ((6, 11), .pdd (10200000) { m := 1370, r := 0, t := 1 } 686 0 0 1),
        ((7, 9), .pdd (261000000) { m := 1370, r := 0, t := 1 } 686 0 0 1),
        ((7, 10), .pdd (66900000) { m := 1370, r := 0, t := 1 } 686 0 0 1),
        ((8, 8), .pdd (3580000000) { m := 1370, r := 0, t := 1 } 686 2 4 10),
        ((8, 9), .pdd (621000000) { m := 1370, r := 0, t := 1 } 686 0 0 1)
      ]
    },
    {
      lamPrev := 36075000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 3 / 200, 39 / 2000, 39 / 2000, 49 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 113 / 2000, 5 / 72, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [1439 / 10000000, 837 / 2500000, 279 / 625000, 5953 / 10000000, 8799 / 10000000, 3607 / 2500000, 10853 / 5000000, 14471 / 5000000, 3859 / 1000000, 16301 / 2500000, 2239 / 200000, 37789 / 2000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 66231 / 100,
        cert := { m := 1324, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1312, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1312, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1312, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1312, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1312, r := 0, t := 1 }),
        ((5, 11), .pdd (1840000) { m := 1345, r := 0, t := 1 } 673 0 0 1),
        ((5, 12), .dmax { m := 1312, r := 0, t := 1 }),
        ((8, 8), .pdd (925000000) { m := 1345, r := 0, t := 1 } 673 0 0 1),
        ((8, 9), .pdd (185000000) { m := 1345, r := 0, t := 1 } 673 0 0 1),
        ((9, 7), .pdd (17500000000) { m := 1345, r := 1 / 2, t := 2 } 673 1 2 10),
        ((9, 8), .pdd (2040000000) { m := 1345, r := 0, t := 1 } 673 0 0 1)
      ]
    },
    {
      lamPrev := 10518000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 39 / 2000, 39 / 2000, 13 / 500, 73 / 2000, 11 / 250, 49 / 1000, 123 / 2000, 5 / 72, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [2249 / 10000000, 3151 / 10000000, 2101 / 5000000, 5603 / 10000000, 2957 / 2500000, 16781 / 10000000, 179 / 80000, 14917 / 5000000, 41507 / 10000000, 55343 / 10000000, 2239 / 200000, 37789 / 2000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 16413 / 25,
        cert := { m := 1313, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 1312, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1312, r := 0, t := 1 }),
        ((5, 10), .pdd (2110000) { m := 1324, r := 3 / 5, t := 2 } 663 2 34 100),
        ((5, 11), .pdd (839000) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((5, 12), .dmax { m := 1312, r := 0, t := 1 }),
        ((6, 9), .pdd (13100000) { m := 1324, r := 0, t := 1 } 663 2 34 100),
        ((6, 10), .pdd (4140000) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((6, 11), .pdd (1650000) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((7, 8), .pdd (134000000) { m := 1324, r := 3 / 5, t := 2 } 663 8 86 1000),
        ((7, 9), .pdd (30400000) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((7, 10), .pdd (9580000) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((9, 7), .pdd (4310000000) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((9, 8), .pdd (591000000) { m := 1324, r := 0, t := 1 } 663 0 0 1)
      ]
    },
    {
      lamPrev := 5321100000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 39 / 2000, 39 / 2000, 59 / 2000, 39 / 1000, 49 / 1000, 13 / 250, 123 / 2000, 5 / 72, 11 / 126, 1 / 9, 13 / 90, 7 / 36, 5 / 18, 4 / 9],
        ds := [2249 / 10000000, 3151 / 10000000, 2101 / 5000000, 5603 / 10000000, 6411 / 5000000, 2137 / 1250000, 4559 / 2000000, 15197 / 5000000, 20263 / 5000000, 10807 / 2000000, 2239 / 200000, 37789 / 2000000, 170353 / 5000000, 67771 / 1000000, 393479 / 2500000, 4814333 / 10000000],
        B' := 65577 / 100,
        cert := { m := 1311, r := 27 / 50, t := 4 }
      },
      closures := [
        ((5, 10), .pdd (1110000) { m := 1313, r := 0, t := 1 } 657 1 48 100),
        ((5, 11), .pdd (462000) { m := 1313, r := 0, t := 1 } 657 0 0 1),
        ((5, 12), .dmax { m := 1312, r := 0, t := 1 }),
        ((6, 9), .pdd (7130000) { m := 1313, r := 0, t := 1 } 657 0 0 1),
        ((6, 10), .pdd (2370000) { m := 1313, r := 0, t := 1 } 657 0 0 1),
        ((6, 11), .pdd (983000) { m := 1313, r := 0, t := 1 } 657 0 0 1),
        ((7, 8), .pdd (60300000) { m := 1313, r := 0, t := 1 } 657 1 4 10),
        ((7, 9), .pdd (14600000) { m := 1313, r := 0, t := 1 } 657 0 0 1),
        ((7, 10), .pdd (4840000) { m := 1313, r := 0, t := 1 } 657 0 0 1),
        ((8, 7), .pdd (1150000000) { m := 1313, r := 0, t := 1 } 657 8 6 100),
        ((8, 8), .pdd (173000000) { m := 1313, r := 0, t := 1 } 657 0 0 1),
        ((8, 9), .pdd (41800000) { m := 1313, r := 0, t := 1 } 657 0 0 1)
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
    535 8 61 1000 modulus_seventeen_W_G primes_seventeen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_G.toFinset, q) = NQ_seventeen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_G_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 17) (M := 128)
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
      simpa [chain_17_G_m0_r0, caps_17_w17_2] using rppAllOKWRat_of_checkRatCapsNat caps_17_w17_2_ok j hj1 hjle R hR0
        (by simpa [caps_17_w17_2] using hRle) (by simpa [caps_17_w17_2] using hcap_ne) s hs)
    chain_17_G_m0_r0_ok

def B_mid1_seventeen_W_G : ℚ := 584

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
        Rs := [1 / 306, 3 / 400, 29 / 2000, 39 / 2000, 51 / 2000, 73 / 2000, 87 / 2000, 49 / 1000, 123 / 2000, 5 / 72, 11 / 126],
        ds := [4271 / 100000000, 9113 / 50000000, 3471 / 6250000, 74049 / 100000000, 107989 / 100000000, 6813 / 4000000, 227101 / 100000000, 151401 / 50000000, 415077 / 100000000, 553437 / 100000000, 559751 / 50000000],
        B' := 16009 / 25,
        cert := { m := 1280, r := 18 / 25, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((5, 10), .pdd (908000) { m := 1309, r := 0, t := 1 } 655 1 4 10),
        ((5, 11), .pdd (419000) { m := 1309, r := 0, t := 1 } 655 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 9), .pdd (4910000) { m := 1309, r := 0, t := 1 } 655 2 22 100),
        ((6, 10), .pdd (1720000) { m := 1309, r := 0, t := 1 } 655 0 0 1),
        ((6, 11), .pdd (794000) { m := 1309, r := 0, t := 1 } 655 0 0 1),
        ((7, 8), .pdd (45200000) { m := 1309, r := 0, t := 1 } 655 1 4 10),
        ((7, 9), .pdd (11700000) { m := 1309, r := 0, t := 1 } 655 0 0 1),
        ((7, 10), .pdd (4100000) { m := 1309, r := 0, t := 1 } 655 0 0 1),
        ((8, 8), .pdd (114000000) { m := 1309, r := 0, t := 1 } 655 0 0 1),
        ((8, 9), .pdd (29500000) { m := 1309, r := 0, t := 1 } 655 0 0 1),
        ((9, 7), .pdd (1180000000) { m := 1309, r := 0, t := 1 } 655 0 0 1),
        ((9, 8), .pdd (193000000) { m := 1309, r := 0, t := 1 } 655 0 0 1)
      ]
    },
    {
      lamPrev := 200240000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 17 / 2000, 3 / 200, 43 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 197 / 800000, 61093 / 100000000, 9489 / 10000000, 34429 / 25000000, 91811 / 50000000, 24483 / 10000000, 8161 / 2500000, 217627 / 50000000, 329051 / 50000000, 87747 / 10000000],
        B' := 6311 / 10,
        cert := { m := 1262, r := 1 / 5, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 11), .pdd (54300) { m := 1280, r := 7 / 10, t := 4 } 641 16 4 100),
        ((4, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((5, 10), .pdd (231000) { m := 1280, r := 0, t := 1 } 641 0 0 1),
        ((5, 11), .pdd (118000) { m := 1280, r := 0, t := 1 } 641 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 9), .pdd (1350000) { m := 1280, r := 0, t := 1 } 641 0 0 1),
        ((6, 10), .pdd (537000) { m := 1280, r := 0, t := 1 } 641 0 0 1),
        ((6, 11), .pdd (274000) { m := 1280, r := 0, t := 1 } 641 0 0 1),
        ((7, 8), .pdd (9030000) { m := 1280, r := 0, t := 1 } 641 0 0 1),
        ((7, 9), .pdd (2750000) { m := 1280, r := 0, t := 1 } 641 0 0 1),
        ((7, 10), .pdd (1100000) { m := 1280, r := 0, t := 1 } 641 0 0 1),
        ((8, 7), .pdd (79400000) { m := 1280, r := 7 / 10, t := 2 } 641 2 3 10),
        ((8, 8), .pdd (16200000) { m := 1280, r := 0, t := 1 } 641 0 0 1),
        ((8, 9), .pdd (4930000) { m := 1280, r := 0, t := 1 } 641 0 0 1),
        ((10, 6), .pdd (3300000000) { m := 1280, r := 0, t := 1 } 641 1 6 10),
        ((10, 7), .pdd (352000000) { m := 1280, r := 0, t := 1 } 641 0 0 1)
      ]
    },
    {
      lamPrev := 67320000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 3 / 200, 49 / 2000, 63 / 2000, 17 / 400, 49 / 1000, 123 / 2000, 141 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 287 / 781250, 24491 / 50000000, 13713 / 12500000, 4571 / 3125000, 19503 / 10000000, 260041 / 100000000, 173361 / 50000000, 57787 / 12500000, 123279 / 20000000, 821861 / 100000000],
        B' := 62689 / 100,
        cert := { m := 1253, r := 39 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 11), .pdd (24800) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((4, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((5, 9), .pdd (266000) { m := 1262, r := 0, t := 1 } 632 2 45 100),
        ((5, 10), .pdd (115000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((5, 11), .pdd (62900) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 8), .pdd (1560000) { m := 1262, r := 0, t := 1 } 632 8 11 100),
        ((6, 9), .pdd (530000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((6, 10), .pdd (230000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((6, 11), .pdd (126000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((9, 6), .pdd (464000000) { m := 1262, r := 1 / 5, t := 2 } 632 16 56 1000),
        ((9, 7), .pdd (60500000) { m := 1262, r := 0, t := 1 } 632 0 0 1),
        ((9, 8), .pdd (14200000) { m := 1262, r := 0, t := 1 } 632 0 0 1)
      ]
    },
    {
      lamPrev := 41055000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 11 / 1000, 3 / 200, 49 / 2000, 7 / 200, 47 / 1000, 107 / 2000, 123 / 2000, 31 / 400, 157 / 2000, 11 / 126],
        ds := [4899 / 100000000, 36467 / 100000000, 48623 / 100000000, 13713 / 12500000, 4571 / 3125000, 19503 / 10000000, 260041 / 100000000, 173361 / 50000000, 57787 / 12500000, 123279 / 20000000, 821861 / 100000000],
        B' := 12517 / 20,
        cert := { m := 1251, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1168, r := 0, t := 1 }),
        ((5, 9), .pdd (157000) { m := 1253, r := 7 / 10, t := 2 } 627 0 0 1),
        ((5, 10), .pdd (70700) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((5, 11), .pdd (39800) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 8), .pdd (855000) { m := 1253, r := 7 / 10, t := 2 } 627 1 1 10),
        ((6, 9), .pdd (305000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((6, 10), .pdd (137000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((6, 11), .pdd (77300) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((7, 7), .pdd (8310000) { m := 1253, r := 7 / 10, t := 2 } 627 1 1 10),
        ((7, 8), .pdd (2090000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((7, 9), .pdd (743000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((7, 10), .pdd (335000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((9, 6), .pdd (199000000) { m := 1253, r := 7 / 10, t := 4 } 627 1 11 100),
        ((9, 7), .pdd (28500000) { m := 1253, r := 0, t := 1 } 627 0 0 1),
        ((9, 8), .pdd (7140000) { m := 1253, r := 0, t := 1 } 627 0 0 1)
      ]
    },
    {
      lamPrev := 36323000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 11 / 1000, 3 / 200, 49 / 2000, 9 / 250, 6 / 125, 11 / 200, 123 / 2000, 157 / 2000, 157 / 2000, 7 / 80],
        ds := [4899 / 100000000, 36467 / 100000000, 48623 / 100000000, 55109 / 50000000, 73479 / 50000000, 39189 / 20000000, 261261 / 100000000, 87087 / 25000000, 29029 / 6250000, 309643 / 50000000, 165143 / 20000000],
        B' := 62553 / 100,
        cert := { m := 1251, r := 3 / 50, t := 4 }
      },
      closures := [
        ((5, 9), .pdd (137000) { m := 1251, r := 7 / 10, t := 2 } 626 1 1 10),
        ((5, 10), .pdd (62400) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (35400) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 8), .pdd (743000) { m := 1251, r := 7 / 10, t := 2 } 626 1 1 10),
        ((6, 9), .pdd (268000) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (122000) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (69100) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (6940000) { m := 1251, r := 7 / 10, t := 4 } 626 1 15 100),
        ((7, 8), .pdd (1770000) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (638000) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (290000) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (167000000) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (24400000) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (6230000) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (18300000000) { m := 1251, r := 7 / 10, t := 4 } 626 1 15 100),
        ((11, 6), .pdd (1000000000) { m := 1251, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 34988000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 11 / 1000, 3 / 200, 49 / 2000, 73 / 2000, 97 / 2000, 11 / 200, 123 / 2000, 157 / 2000, 157 / 2000, 11 / 125],
        ds := [639 / 10000000, 1791 / 5000000, 597 / 1250000, 11151 / 10000000, 3717 / 2500000, 1239 / 625000, 26433 / 10000000, 7049 / 2000000, 23497 / 5000000, 62659 / 10000000, 41773 / 5000000],
        B' := 62279 / 100,
        cert := { m := 1245, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1168, r := 0, t := 1 }),
        ((5, 9), .pdd (131000) { m := 1251, r := 0, t := 1 } 626 1 47 100),
        ((5, 10), .pdd (59500) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (33800) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 8), .pdd (706000) { m := 1251, r := 0, t := 1 } 626 1 47 100),
        ((6, 9), .pdd (255000) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (116000) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (66200) { m := 1251, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (17000000000) { m := 1251, r := 0, t := 1 } 626 2 235 1000),
        ((11, 6), .pdd (941000000) { m := 1251, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 25320000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 3 / 200, 49 / 2000, 39 / 1000, 49 / 1000, 59 / 1000, 123 / 2000, 157 / 2000, 157 / 2000, 187 / 2000],
        ds := [809 / 10000000, 3509 / 10000000, 4679 / 10000000, 381 / 312500, 16257 / 10000000, 5419 / 2500000, 14451 / 5000000, 38537 / 10000000, 51383 / 10000000, 68511 / 10000000, 103189 / 10000000],
        B' := 30701 / 50,
        cert := { m := 1228, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 16), .dmax { m := 1168, r := 0, t := 1 }),
        ((5, 9), .pdd (93100) { m := 1245, r := 1 / 2, t := 2 } 623 1 2 10),
        ((5, 10), .pdd (43500) { m := 1245, r := 0, t := 1 } 623 0 0 1),
        ((5, 11), .pdd (25200) { m := 1245, r := 0, t := 1 } 623 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 8), .pdd (536000) { m := 1245, r := 0, t := 1 } 623 0 0 1),
        ((6, 9), .pdd (200000) { m := 1245, r := 0, t := 1 } 623 0 0 1),
        ((6, 10), .pdd (93500) { m := 1245, r := 0, t := 1 } 623 0 0 1),
        ((6, 11), .pdd (54200) { m := 1245, r := 0, t := 1 } 623 0 0 1),
        ((7, 7), .pdd (4190000) { m := 1245, r := 1 / 2, t := 2 } 623 1 2 10),
        ((7, 8), .pdd (1120000) { m := 1245, r := 0, t := 1 } 623 0 0 1),
        ((7, 9), .pdd (419000) { m := 1245, r := 0, t := 1 } 623 0 0 1),
        ((7, 10), .pdd (196000) { m := 1245, r := 0, t := 1 } 623 0 0 1),
        ((11, 5), .pdd (8620000000) { m := 1245, r := 1 / 2, t := 2 } 623 1 2 10),
        ((11, 6), .pdd (522000000) { m := 1245, r := 0, t := 1 } 623 0 0 1)
      ]
    },
    {
      lamPrev := 9030500000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 39 / 2000, 3 / 100, 39 / 1000, 49 / 1000, 123 / 2000, 29 / 400, 157 / 2000, 173 / 2000, 51 / 500],
        ds := [809 / 10000000, 4029 / 10000000, 81 / 78125, 1823 / 1250000, 9723 / 5000000, 25929 / 10000000, 34573 / 10000000, 23049 / 5000000, 7683 / 1250000, 2561 / 312500, 58429 / 5000000],
        B' := 59437 / 100,
        cert := { m := 1188, r := 37 / 50, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (1860) { m := 1228, r := 0, t := 1 } 615 4 24 100),
        ((3, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 10), .pdd (9950) { m := 1228, r := 0, t := 1 } 615 2 49 100),
        ((4, 11), .pdd (6150) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((7, 7), .pdd (1460000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (449000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (186000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (93900) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 6), .pdd (15300000) { m := 1228, r := 0, t := 1 } 615 16 6 100),
        ((8, 7), .pdd (2890000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 8), .pdd (885000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((8, 9), .pdd (366000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((10, 5), .pdd (950000000) { m := 1228, r := 0, t := 1 } 615 32 306 10000),
        ((10, 6), .pdd (76500000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((10, 7), .pdd (14400000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((11, 5), .pdd (1480000000) { m := 1228, r := 0, t := 1 } 615 0 0 1),
        ((11, 6), .pdd (119000000) { m := 1228, r := 0, t := 1 } 615 0 0 1)
      ]
    },
    {
      lamPrev := 894370000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 49 / 2000, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 157 / 2000, 47 / 500, 51 / 500, 13 / 125],
        ds := [2249 / 10000000, 6749 / 10000000, 11461 / 10000000, 7641 / 5000000, 20377 / 10000000, 2717 / 1000000, 36227 / 10000000, 48303 / 10000000, 16101 / 2500000, 5367 / 625000, 1789 / 156250],
        B' := 57783 / 100,
        cert := { m := 1155, r := 33 / 50, t := 6 }
      },
      closures := [
        ((1, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 11), .pdd (603) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((3, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 9), .pdd (2940) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((4, 10), .pdd (1780) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((4, 11), .pdd (1270) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((4, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((5, 8), .pdd (12800) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((5, 9), .pdd (6670) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((5, 10), .pdd (4030) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((5, 11), .pdd (2870) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 7), .pdd (66500) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((6, 8), .pdd (27600) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((6, 9), .pdd (14300) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((6, 10), .pdd (8660) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((6, 11), .pdd (6170) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((7, 6), .pdd (463000) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((7, 7), .pdd (134000) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((7, 8), .pdd (55600) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((7, 9), .pdd (28900) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((7, 10), .pdd (17400) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((8, 6), .pdd (952000) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((8, 7), .pdd (275000) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((8, 8), .pdd (114000) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((8, 9), .pdd (59400) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((9, 5), .pdd (10400000) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((9, 6), .pdd (1580000) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((9, 7), .pdd (457000) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((9, 8), .pdd (190000) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((10, 5), .pdd (21900000) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((10, 6), .pdd (3340000) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((10, 7), .pdd (965000) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((11, 4), .pdd (1350000000) { m := 1188, r := 37 / 50, t := 2 } 595 4 157 1000),
        ((11, 5), .pdd (56500000) { m := 1188, r := 0, t := 1 } 595 0 0 1),
        ((11, 6), .pdd (8610000) { m := 1188, r := 0, t := 1 } 595 0 0 1)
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
        Rs := [1 / 306, 3 / 400, 3 / 200, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 103 / 2000, 123 / 2000, 5 / 72],
        ds := [4271 / 100000000, 9113 / 50000000, 3471 / 6250000, 74049 / 100000000, 128227 / 100000000, 17097 / 10000000, 227961 / 100000000, 303949 / 100000000, 202633 / 50000000, 108071 / 20000000],
        B' := 2529 / 4,
        cert := { m := 1264, r := 1 / 2, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((5, 10), .pdd (414000) { m := 1295, r := 0, t := 1 } 648 1 4 10),
        ((5, 11), .pdd (200000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 9), .pdd (2410000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((6, 10), .pdd (961000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((6, 11), .pdd (464000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((7, 8), .pdd (16400000) { m := 1295, r := 0, t := 1 } 648 2 2 10),
        ((7, 9), .pdd (4930000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((7, 10), .pdd (1960000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((8, 7), .pdd (263000000) { m := 1295, r := 0, t := 1 } 648 1 4 10),
        ((8, 8), .pdd (48400000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((8, 9), .pdd (14500000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((9, 7), .pdd (511000000) { m := 1295, r := 0, t := 1 } 648 0 0 1),
        ((9, 8), .pdd (94000000) { m := 1295, r := 0, t := 1 } 648 0 0 1)
      ]
    },
    {
      lamPrev := 60493000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 3 / 200, 49 / 2000, 31 / 1000, 1 / 25, 49 / 1000, 123 / 2000, 133 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 287 / 781250, 24491 / 50000000, 24231 / 20000000, 8077 / 5000000, 215387 / 100000000, 287183 / 100000000, 382911 / 100000000, 510549 / 100000000, 69593 / 10000000],
        B' := 61121 / 100,
        cert := { m := 1222, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 11), .pdd (28200) { m := 1264, r := 0, t := 1 } 633 0 0 1),
        ((4, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 8), .pdd (1830000) { m := 1264, r := 1 / 2, t := 2 } 633 8 93 1000),
        ((6, 9), .pdd (658000) { m := 1264, r := 0, t := 1 } 633 0 0 1),
        ((6, 10), .pdd (301000) { m := 1264, r := 0, t := 1 } 633 0 0 1),
        ((6, 11), .pdd (162000) { m := 1264, r := 0, t := 1 } 633 0 0 1),
        ((8, 7), .pdd (30300000) { m := 1264, r := 0, t := 1 } 633 0 0 1),
        ((8, 8), .pdd (7080000) { m := 1264, r := 0, t := 1 } 633 0 0 1),
        ((8, 9), .pdd (2540000) { m := 1264, r := 0, t := 1 } 633 0 0 1),
        ((9, 6), .pdd (588000000) { m := 1264, r := 1 / 2, t := 2 } 633 4 187 1000),
        ((9, 7), .pdd (75800000) { m := 1264, r := 0, t := 1 } 633 0 0 1),
        ((9, 8), .pdd (17700000) { m := 1264, r := 0, t := 1 } 633 0 0 1),
        ((10, 6), .pdd (1040000000) { m := 1264, r := 0, t := 1 } 633 0 0 1),
        ((10, 7), .pdd (134000000) { m := 1264, r := 0, t := 1 } 633 0 0 1)
      ]
    },
    {
      lamPrev := 5089100000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 11 / 1000, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 3 / 40, 157 / 2000, 179 / 2000],
        ds := [809 / 10000000, 4029 / 10000000, 81 / 78125, 15669 / 10000000, 5223 / 2500000, 27857 / 10000000, 37143 / 10000000, 12381 / 2500000, 66033 / 10000000, 22011 / 2500000],
        B' := 58351 / 100,
        cert := { m := 1167, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 16), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 12), .pdd (1660) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((3, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 10), .pdd (8240) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((4, 11), .pdd (5160) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((4, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((5, 9), .pdd (36100) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((5, 10), .pdd (20000) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((5, 11), .pdd (12600) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 8), .pdd (170000) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((6, 9), .pdd (77700) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((6, 10), .pdd (43000) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((6, 11), .pdd (27000) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((7, 7), .pdd (994000) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((7, 8), .pdd (321000) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((7, 9), .pdd (147000) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((7, 10), .pdd (81400) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((8, 6), .pdd (8760000) { m := 1222, r := 2 / 5, t := 2 } 612 4 197 1000),
        ((8, 7), .pdd (1780000) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((8, 8), .pdd (576000) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((8, 9), .pdd (264000) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((9, 6), .pdd (22600000) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((9, 7), .pdd (4600000) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((9, 8), .pdd (1490000) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((10, 5), .pdd (475000000) { m := 1222, r := 2 / 5, t := 2 } 612 8 98 1000),
        ((10, 6), .pdd (42700000) { m := 1222, r := 0, t := 1 } 612 0 0 1),
        ((10, 7), .pdd (8700000) { m := 1222, r := 0, t := 1 } 612 0 0 1)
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
        Rs := [7 / 2000, 11 / 1000, 3 / 200, 49 / 2000, 67 / 2000, 43 / 1000, 49 / 1000, 123 / 2000, 67 / 1000],
        ds := [4899 / 100000000, 36467 / 100000000, 48623 / 100000000, 123081 / 100000000, 164109 / 100000000, 54703 / 25000000, 1167 / 400000, 389001 / 100000000, 518669 / 100000000],
        B' := 29613 / 50,
        cert := { m := 1184, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 11), .pdd (26500) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((4, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((5, 9), .pdd (241000) { m := 1260, r := 9 / 10, t := 4 } 631 8 66 1000),
        ((5, 10), .pdd (112000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((5, 11), .pdd (60500) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 8), .pdd (1430000) { m := 1260, r := 9 / 10, t := 4 } 631 2 26 100),
        ((6, 9), .pdd (523000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((6, 10), .pdd (242000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((6, 11), .pdd (131000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((7, 8), .pdd (3580000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((7, 9), .pdd (1310000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((7, 10), .pdd (607000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((8, 7), .pdd (24700000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((8, 8), .pdd (6400000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((8, 9), .pdd (2350000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((9, 6), .pdd (414000000) { m := 1260, r := 9 / 10, t := 2 } 631 2 26 100),
        ((9, 7), .pdd (60200000) { m := 1260, r := 0, t := 1 } 631 0 0 1),
        ((9, 8), .pdd (15600000) { m := 1260, r := 0, t := 1 } 631 0 0 1)
      ]
    },
    {
      lamPrev := 427560000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 49 / 2000, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 157 / 2000, 47 / 500],
        ds := [2249 / 10000000, 6749 / 10000000, 469 / 312500, 23071 / 10000000, 15381 / 5000000, 5127 / 1250000, 1709 / 312500, 36459 / 5000000, 106939 / 10000000],
        B' := 13291 / 25,
        cert := { m := 1063, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 11), .pdd (587) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((3, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 9), .pdd (2640) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((4, 10), .pdd (1720) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((4, 11), .pdd (1230) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((4, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((5, 8), .pdd (10500) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((5, 9), .pdd (5990) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((5, 10), .pdd (3910) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((5, 11), .pdd (2790) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 7), .pdd (47900) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((6, 8), .pdd (22500) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((6, 9), .pdd (12900) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((6, 10), .pdd (8400) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((6, 11), .pdd (6000) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((7, 6), .pdd (290000) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((7, 7), .pdd (96600) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((7, 8), .pdd (45300) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((7, 9), .pdd (25900) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((7, 10), .pdd (16900) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((8, 6), .pdd (597000) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((8, 7), .pdd (198000) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((8, 8), .pdd (93100) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((8, 9), .pdd (53300) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((9, 5), .pdd (5850000) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((9, 6), .pdd (992000) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((9, 7), .pdd (330000) { m := 1184, r := 0, t := 1 } 593 0 0 1),
        ((9, 8), .pdd (155000) { m := 1184, r := 0, t := 1 } 593 0 0 1)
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
        Rs := [9 / 2000, 11 / 1000, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 17 / 250],
        ds := [809 / 10000000, 4029 / 10000000, 81 / 78125, 8801 / 5000000, 2347 / 1000000, 15647 / 5000000, 20863 / 5000000, 11127 / 2000000],
        B' := 55129 / 100,
        cert := { m := 1102, r := 29 / 50, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 12), .pdd (2290) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((3, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 10), .pdd (12200) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((4, 11), .pdd (7370) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((4, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((5, 9), .pdd (56200) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((5, 10), .pdd (29700) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((5, 11), .pdd (17900) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 8), .pdd (277000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((6, 9), .pdd (121000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((6, 10), .pdd (63800) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((6, 11), .pdd (38500) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((7, 7), .pdd (1610000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((7, 8), .pdd (524000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((7, 9), .pdd (229000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((7, 10), .pdd (121000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((8, 6), .pdd (18500000) { m := 1229, r := 4 / 5, t := 2 } 615 0 0 1),
        ((8, 7), .pdd (3790000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((8, 8), .pdd (1240000) { m := 1229, r := 0, t := 1 } 615 0 0 1),
        ((8, 9), .pdd (539000) { m := 1229, r := 0, t := 1 } 615 0 0 1)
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
        Rs := [3 / 400, 3 / 200, 53 / 2000, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000],
        ds := [2249 / 10000000, 6749 / 10000000, 1853 / 1000000, 24707 / 10000000, 32943 / 10000000, 10981 / 2500000, 29283 / 5000000],
        B' := 5039 / 10,
        cert := { m := 1007, r := 4 / 5, t := 6 }
      },
      closures := [
        ((1, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 10), .pdd (817) { m := 1183, r := 0, t := 1 } 592 1 4 10),
        ((3, 11), .pdd (580) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((3, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 9), .pdd (2870) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((4, 10), .pdd (1860) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((4, 11), .pdd (1320) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((4, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((5, 8), .pdd (11500) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 9), .pdd (6520) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 10), .pdd (4220) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 11), .pdd (3000) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 7), .pdd (53400) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 8), .pdd (24700) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 9), .pdd (14000) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 10), .pdd (9070) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((6, 11), .pdd (6440) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((7, 6), .pdd (321000) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((7, 7), .pdd (107000) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((7, 8), .pdd (49800) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((7, 9), .pdd (28200) { m := 1183, r := 0, t := 1 } 592 0 0 1),
        ((7, 10), .pdd (18300) { m := 1183, r := 0, t := 1 } 592 0 0 1)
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
        ((1, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 10), .pdd (1170) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((3, 11), .pdd (794) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((3, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 9), .pdd (4590) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((4, 10), .pdd (2820) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((4, 11), .pdd (1920) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((4, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((5, 8), .pdd (19600) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 9), .pdd (10400) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 10), .pdd (6400) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 11), .pdd (4350) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((6, 7), .pdd (98100) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 8), .pdd (42100) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 9), .pdd (22400) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 10), .pdd (13800) { m := 1176, r := 0, t := 1 } 589 0 0 1),
        ((6, 11), .pdd (9340) { m := 1176, r := 0, t := 1 } 589 0 0 1)
      ]
    }
  ]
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
        Rs := [19 / 2000, 33 / 2000, 7 / 250, 149 / 4000, 47 / 1000],
        ds := [3609 / 10000000, 7279 / 10000000, 18841 / 10000000, 12561 / 5000000, 33497 / 10000000],
        B' := 52773 / 100,
        cert := { m := 1055, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 12), .pdd (536) { m := 1200, r := 0, t := 1 } 601 2 3 10),
        ((2, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 10), .pdd (3020) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((3, 11), .pdd (1860) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((3, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 9), .pdd (13400) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((4, 10), .pdd (7300) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((4, 11), .pdd (4500) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((4, 12), .dmax { m := 1168, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1168, r := 0, t := 1 }),
        ((5, 8), .pdd (66800) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((5, 9), .pdd (30400) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((5, 10), .pdd (16600) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((5, 11), .pdd (10200) { m := 1200, r := 0, t := 1 } 601 0 0 1),
        ((5, 12), .dmax { m := 1168, r := 0, t := 1 })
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
    535 8 61 1000 modulus_seventeen_W_G primes_seventeen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_G.toFinset, q) = NQ_seventeen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_G_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 17) (M := 128)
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
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_17_w17_2_ok j hj1 hjle R hR0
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

def B_mid2_seventeen_W_G : ℚ := 541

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
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 3 / 100, 39 / 1000, 49 / 1000, 113 / 2000, 123 / 2000, 77 / 1000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 141117 / 100000000, 188157 / 100000000, 250877 / 100000000, 334503 / 100000000, 89201 / 20000000, 329051 / 50000000, 87747 / 10000000],
        B' := 63961 / 100,
        cert := { m := 1279, r := 11 / 50, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (165) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 13), .pdd (163) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 10), .pdd (354) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 11), .pdd (340) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 12), .pdd (332) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 9), .pdd (890) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 10), .pdd (776) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 11), .pdd (746) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 8), .pdd (2200) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 9), .pdd (1820) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 10), .pdd (1590) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 7), .pdd (6600) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 8), .pdd (5000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 9), .pdd (4130) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 7), .pdd (16600) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 8), .pdd (12600) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 6), .pdd (37900) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 7), .pdd (24700) { m := 1168, r := 0, t := 1 } 584 0 0 1)
      ]
    },
    {
      lamPrev := 183320000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 29 / 2000, 49 / 2000, 31 / 1000, 41 / 1000, 49 / 1000, 123 / 2000, 143 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 64803 / 100000000, 109923 / 100000000, 36641 / 25000000, 195419 / 100000000, 260559 / 100000000, 347413 / 100000000, 231609 / 50000000, 4941 / 800000, 1647 / 200000],
        B' := 31599 / 50,
        cert := { m := 1263, r := 24 / 25, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (163 / 2) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 11), .pdd (198) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .pdd (186) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((5, 10), .pdd (564) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 11), .pdd (517) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 12), .pdd (485) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 8), .pdd (1860) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 9), .pdd (1430) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 10), .pdd (1180) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 11), .pdd (1080) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 7), .pdd (11000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 8), .pdd (7580) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 9), .pdd (5820) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 6), .pdd (38000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 7), .pdd (21800) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 8), .pdd (15100) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 6), .pdd (84600) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 7), .pdd (48700) { m := 1168, r := 0, t := 1 } 584 0 0 1)
      ]
    },
    {
      lamPrev := 74717000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 71 / 2000, 6 / 125, 7 / 125, 123 / 2000, 157 / 2000, 157 / 2000, 189 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 1107089 / 100000000],
        B' := 15564 / 25,
        cert := { m := 1245, r := 3 / 25, t := 2 }
      },
      closures := [
        ((3, 13), .pdd (483 / 5) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((5, 9), .pdd (727) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 10), .pdd (581) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 11), .pdd (519) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 12), .pdd (478) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 8), .pdd (1870) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 9), .pdd (1380) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 10), .pdd (1110) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 11), .pdd (989) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 7), .pdd (6470) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 8), .pdd (4260) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 9), .pdd (3150) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 10), .pdd (2520) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 6), .pdd (44200) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 7), .pdd (23800) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 8), .pdd (15700) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((11, 5), .pdd (526000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((11, 6), .pdd (197000) { m := 1168, r := 0, t := 1 } 584 0 0 1)
      ]
    },
    {
      lamPrev := 24649000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 33 / 2000, 53 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 69 / 1000, 157 / 2000, 169 / 2000, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 86391 / 100000000, 2821 / 2000000, 188067 / 100000000, 250757 / 100000000, 334343 / 100000000, 445791 / 100000000, 594389 / 100000000, 792519 / 100000000, 1305369 / 100000000],
        B' := 30457 / 50,
        cert := { m := 1218, r := 7 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 12), .pdd (122) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 13), .pdd (113) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 10), .pdd (351) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 11), .pdd (305) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .pdd (273) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((5, 9), .pdd (889) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 10), .pdd (685) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 11), .pdd (595) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 12), .pdd (533) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 8), .pdd (2700) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 9), .pdd (1910) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 10), .pdd (1470) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 11), .pdd (1280) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 7), .pdd (8250) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 8), .pdd (5110) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 9), .pdd (3620) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 10), .pdd (2790) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 6), .pdd (37400) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 7), .pdd (18700) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 8), .pdd (11600) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 9), .pdd (8190) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 5), .pdd (528000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 6), .pdd (177000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 7), .pdd (88200) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((11, 5), .pdd (759000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((11, 6), .pdd (254000) { m := 1168, r := 0, t := 1 } 584 0 0 1)
      ]
    },
    {
      lamPrev := 5085600000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 17 / 2000, 39 / 2000, 31 / 1000, 87 / 2000, 111 / 2000, 123 / 2000, 157 / 2000, 81 / 1000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 197 / 800000, 55909 / 50000000, 149091 / 100000000, 198789 / 100000000, 265053 / 100000000, 70681 / 20000000, 471207 / 100000000, 157069 / 25000000, 418851 / 50000000, 139617 / 12500000],
        B' := 30121 / 50,
        cert := { m := 1204, r := 21 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (115 / 2) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 12), .pdd (152) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 13), .pdd (136) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 10), .pdd (451) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 11), .pdd (375) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .pdd (325) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((5, 8), .pdd (1870) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 9), .pdd (1240) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 10), .pdd (905) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 11), .pdd (753) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 12), .dmax { m := 1082, r := 0, t := 1 }),
        ((6, 7), .pdd (6560) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 8), .pdd (3740) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 9), .pdd (2480) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 10), .pdd (1810) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 11), .pdd (1510) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 6), .pdd (57100) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 7), .pdd (25400) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 8), .pdd (14500) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 9), .pdd (9610) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 5), .pdd (529000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 6), .pdd (152000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 7), .pdd (67600) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 8), .pdd (38600) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 5), .pdd (699000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 6), .pdd (200000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 7), .pdd (89300) { m := 1168, r := 0, t := 1 } 584 0 0 1)
      ]
    },
    {
      lamPrev := 2305500000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 21 / 2000, 43 / 2000, 33 / 1000, 47 / 1000, 229 / 4000, 137 / 2000, 157 / 2000, 47 / 500, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 2489 / 6250000, 111407 / 100000000, 148543 / 100000000, 99029 / 50000000, 132039 / 50000000, 44013 / 12500000, 469473 / 100000000, 125193 / 20000000, 834621 / 100000000, 278207 / 25000000],
        B' := 59861 / 100,
        cert := { m := 1197, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (587 / 10) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 11), .pdd (196) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 12), .pdd (167) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 13), .pdd (147) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 9), .pdd (734) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 10), .pdd (523) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 11), .pdd (426) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .pdd (362) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((5, 8), .pdd (2190) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 9), .pdd (1400) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 10), .pdd (1000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 11), .pdd (814) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 12), .dmax { m := 1082, r := 0, t := 1 }),
        ((6, 7), .pdd (8610) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 8), .pdd (4710) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 9), .pdd (3020) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 10), .pdd (2150) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 11), .pdd (1750) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 6), .pdd (41100) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 7), .pdd (17300) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 8), .pdd (9480) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 9), .pdd (6080) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 10), .pdd (4330) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 5), .pdd (530000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 6), .pdd (140000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 7), .pdd (59200) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 8), .pdd (32400) { m := 1168, r := 0, t := 1 } 584 0 0 1)
      ]
    },
    {
      lamPrev := 1473700000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 3 / 125, 37 / 1000, 47 / 1000, 229 / 4000, 137 / 2000, 157 / 2000, 47 / 500, 51 / 500, 41 / 400],
        ds := [4271 / 100000000, 44123 / 100000000, 56199 / 50000000, 18733 / 12500000, 199819 / 100000000, 133213 / 50000000, 71047 / 20000000, 473647 / 100000000, 63153 / 10000000, 21051 / 2500000, 7017 / 625000],
        B' := 29853 / 50,
        cert := { m := 1194, r := 3 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (312 / 5) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 11), .pdd (197) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 12), .pdd (166) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 13), .pdd (145) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 9), .pdd (725) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 10), .pdd (509) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 11), .pdd (409) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .pdd (344) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((11, 4), .pdd (41900000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((11, 5), .pdd (3980000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((11, 6), .pdd (1010000) { m := 1168, r := 0, t := 1 } 584 0 0 1)
      ]
    },
    {
      lamPrev := 1228300000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 49 / 2000, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 157 / 2000, 47 / 500, 51 / 500, 53 / 500],
        ds := [4271 / 100000000, 44123 / 100000000, 15037 / 12500000, 32079 / 20000000, 10693 / 5000000, 285147 / 100000000, 95049 / 25000000, 506929 / 100000000, 337953 / 50000000, 112651 / 12500000, 1201611 / 100000000],
        B' := 59187 / 100,
        cert := { m := 1183, r := 37 / 50, t := 4 }
      },
      closures := [
        ((3, 11), .pdd (203) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 12), .pdd (170) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 13), .pdd (148) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 9), .pdd (763) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 10), .pdd (532) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 11), .pdd (426) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .pdd (357) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((11, 4), .pdd (42100000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((11, 5), .pdd (3900000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((11, 6), .pdd (970000) { m := 1168, r := 0, t := 1 } 584 0 0 1)
      ]
    },
    {
      lamPrev := 666570000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 23 / 2000, 49 / 2000, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 51 / 500, 239 / 2000],
        ds := [4271 / 100000000, 48623 / 100000000, 152349 / 100000000, 50783 / 25000000, 270843 / 100000000, 2889 / 800000, 963 / 200000, 321 / 50000, 107 / 12500, 570667 / 50000000, 193793 / 12500000],
        B' := 28641 / 50,
        cert := { m := 1145, r := 16 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (811 / 10) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 14), .pdd (358 / 5) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((8, 5), .pdd (622000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 6), .pdd (146000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 7), .pdd (56300) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 8), .pdd (28800) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 9), .pdd (17500) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((11, 4), .pdd (41800000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((11, 5), .pdd (3530000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((11, 6), .pdd (828000) { m := 1168, r := 0, t := 1 } 584 0 0 1)
      ]
    },
    {
      lamPrev := 70843000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000, 253 / 2000],
        ds := [809 / 10000000, 6357 / 5000000, 2119 / 1250000, 22603 / 10000000, 15069 / 5000000, 5023 / 1250000, 53579 / 10000000, 71439 / 10000000, 95253 / 10000000, 25401 / 2000000, 8467 / 500000],
        B' := 2756 / 5,
        cert := { m := 1102, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1082, r := 0, t := 1 }),
        ((2, 12), .pdd (218 / 5) { m := 1145, r := 3 / 5, t := 2 } 573 1 18 100),
        ((2, 13), .pdd (194 / 5) { m := 1145, r := 0, t := 1 } 573 0 0 1),
        ((2, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 10), .pdd (155) { m := 1145, r := 0, t := 1 } 573 0 0 1),
        ((3, 11), .pdd (129) { m := 1145, r := 0, t := 1 } 573 0 0 1),
        ((3, 12), .pdd (112) { m := 1145, r := 0, t := 1 } 573 0 0 1),
        ((3, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((10, 4), .pdd (3850000) { m := 1145, r := 0, t := 1 } 573 0 0 1),
        ((10, 5), .pdd (519000) { m := 1145, r := 0, t := 1 } 573 0 0 1),
        ((10, 6), .pdd (160000) { m := 1145, r := 0, t := 1 } 573 0 0 1),
        ((10, 7), .pdd (73500) { m := 1145, r := 0, t := 1 } 573 0 0 1),
        ((11, 4), .pdd (5940000) { m := 1145, r := 0, t := 1 } 573 0 0 1),
        ((11, 5), .pdd (801000) { m := 1145, r := 0, t := 1 } 573 0 0 1),
        ((11, 6), .pdd (246000) { m := 1145, r := 0, t := 1 } 573 0 0 1)
      ]
    },
    {
      lamPrev := 5571000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000, 253 / 2000],
        ds := [2249 / 10000000, 11811 / 10000000, 8469 / 5000000, 2823 / 1250000, 941 / 312500, 803 / 200000, 26767 / 5000000, 71379 / 10000000, 23793 / 2500000, 7931 / 625000, 33839 / 2000000],
        B' := 2716 / 5,
        cert := { m := 1086, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1082, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 2173700000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000, 253 / 2000],
        ds := [3609 / 10000000, 10451 / 10000000, 8469 / 5000000, 2823 / 1250000, 941 / 312500, 803 / 200000, 26767 / 5000000, 71379 / 10000000, 23793 / 2500000, 7931 / 625000, 33839 / 2000000],
        B' := 27011 / 50,
        cert := { m := 1080, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (143 / 50) { m := 1086, r := 0, t := 1 } 544 0 0 1),
        ((1, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1082, r := 0, t := 1 })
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
        Rs := [1 / 306, 1 / 144, 1 / 80, 43 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 8641 / 20000000, 20933 / 20000000, 69777 / 50000000, 23259 / 12500000, 248097 / 100000000, 330797 / 100000000, 441063 / 100000000, 29747 / 3125000],
        B' := 15617 / 25,
        cert := { m := 1249, r := 9 / 25, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (2011 / 25) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 11), .pdd (194) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .pdd (186) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((5, 10), .pdd (453) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 11), .pdd (423) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 12), .pdd (404) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 9), .pdd (1160) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 10), .pdd (1050) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 11), .pdd (983) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 8), .pdd (2770) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 9), .pdd (2370) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 10), .pdd (2150) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 7), .pdd (6780) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 8), .pdd (4970) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 9), .pdd (4250) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 7), .pdd (21700) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 8), .pdd (15900) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 6), .pdd (48200) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 7), .pdd (30000) { m := 1168, r := 0, t := 1 } 584 0 0 1)
      ]
    },
    {
      lamPrev := 24825000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 33 / 2000, 13 / 500, 39 / 1000, 49 / 1000, 123 / 2000, 127 / 2000, 157 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 9113 / 50000000, 86391 / 100000000, 30241 / 25000000, 80643 / 50000000, 215049 / 100000000, 286733 / 100000000, 382311 / 100000000, 127437 / 25000000, 135933 / 20000000],
        B' := 61263 / 100,
        cert := { m := 1225, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 12), .pdd (121) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 13), .pdd (111) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 10), .pdd (356) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 11), .pdd (309) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .pdd (277) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((5, 9), .pdd (815) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 10), .pdd (676) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 11), .pdd (587) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 12), .pdd (527) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 8), .pdd (2290) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 9), .pdd (1750) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 10), .pdd (1450) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 11), .pdd (1260) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 7), .pdd (6820) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 8), .pdd (4330) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 9), .pdd (3310) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 10), .pdd (2750) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 6), .pdd (37900) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 7), .pdd (19500) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 8), .pdd (12400) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 9), .pdd (9460) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 6), .pdd (61300) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 7), .pdd (31600) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 8), .pdd (20000) { m := 1168, r := 0, t := 1 } 584 0 0 1)
      ]
    },
    {
      lamPrev := 6011400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 125, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 157 / 2000, 157 / 2000, 1 / 10],
        ds := [4271 / 100000000, 10663 / 50000000, 125241 / 100000000, 166989 / 100000000, 222653 / 100000000, 296871 / 100000000, 395829 / 100000000, 131943 / 25000000, 43981 / 6250000, 767473 / 50000000],
        B' := 58477 / 100,
        cert := { m := 1169, r := 27 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (287 / 5) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 12), .pdd (144) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 13), .pdd (129) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 10), .pdd (424) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 11), .pdd (354) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .pdd (308) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((8, 6), .pdd (42200) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 7), .pdd (19700) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 8), .pdd (11600) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 9), .pdd (8350) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 5), .pdd (522000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 6), .pdd (159000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 7), .pdd (73900) { m := 1168, r := 0, t := 1 } 584 0 0 1)
      ]
    },
    {
      lamPrev := 226730000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 3 / 200, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 207 / 2000],
        ds := [4899 / 100000000, 85091 / 100000000, 19443 / 12500000, 207393 / 100000000, 11061 / 4000000, 3687 / 1000000, 491601 / 100000000, 655469 / 100000000, 873959 / 100000000, 1165279 / 100000000],
        B' := 56129 / 100,
        cert := { m := 1122, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1082, r := 0, t := 1 }),
        ((2, 13), .pdd (853 / 10) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 14), .pdd (74) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 10), .pdd (360) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 11), .pdd (275) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 12), .pdd (222) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 9), .pdd (1220) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 10), .pdd (869) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 11), .pdd (665) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((5, 8), .pdd (4410) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 9), .pdd (2770) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 10), .pdd (1970) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 11), .pdd (1510) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 12), .dmax { m := 1082, r := 0, t := 1 }),
        ((6, 7), .pdd (19100) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 8), .pdd (9470) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 9), .pdd (5960) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 10), .pdd (4230) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 11), .pdd (3240) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 6), .pdd (104000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 7), .pdd (38500) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 8), .pdd (19100) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 9), .pdd (12000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 10), .pdd (8530) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 5), .pdd (909000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 6), .pdd (200000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 7), .pdd (73800) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 8), .pdd (36500) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 9), .pdd (23000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 5), .pdd (1620000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 6), .pdd (357000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 7), .pdd (132000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 8), .pdd (65200) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 4), .pdd (42400000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 5), .pdd (3250000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 6), .pdd (715000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((10, 7), .pdd (264000) { m := 1168, r := 0, t := 1 } 584 0 0 1)
      ]
    },
    {
      lamPrev := 14318000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000],
        ds := [1439 / 10000000, 12621 / 10000000, 859 / 500000, 22907 / 10000000, 30543 / 10000000, 1629 / 400000, 543 / 100000, 72401 / 10000000, 19307 / 2000000, 64357 / 5000000],
        B' := 27101 / 50,
        cert := { m := 1084, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1082, r := 0, t := 1 }),
        ((2, 12), .pdd (116 / 5) { m := 1122, r := 0, t := 1 } 562 0 0 1),
        ((2, 13), .pdd (109 / 5) { m := 1122, r := 0, t := 1 } 562 0 0 1),
        ((2, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((10, 4), .pdd (274000) { m := 1122, r := 0, t := 1 } 562 0 0 1),
        ((10, 5), .pdd (70900) { m := 1122, r := 0, t := 1 } 562 0 0 1),
        ((10, 6), .pdd (32300) { m := 1122, r := 0, t := 1 } 562 0 0 1),
        ((10, 7), .pdd (19400) { m := 1122, r := 0, t := 1 } 562 0 0 1)
      ]
    },
    {
      lamPrev := 1483300000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000],
        ds := [3609 / 10000000, 10451 / 10000000, 859 / 500000, 22907 / 10000000, 30543 / 10000000, 1629 / 400000, 543 / 100000, 72401 / 10000000, 19307 / 2000000, 64357 / 5000000],
        B' := 2679 / 5,
        cert := { m := 1071, r := 3 / 5, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (141 / 50) { m := 1084, r := 0, t := 1 } 543 0 0 1),
        ((1, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1082, r := 0, t := 1 })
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
        Rs := [1 / 306, 7 / 1000, 3 / 200, 49 / 2000, 19 / 500, 49 / 1000, 111 / 2000, 123 / 2000, 157 / 2000],
        ds := [4271 / 100000000, 7663 / 50000000, 8799 / 12500000, 73779 / 50000000, 24593 / 12500000, 131163 / 50000000, 43721 / 12500000, 233179 / 50000000, 29747 / 3125000],
        B' := 29239 / 50,
        cert := { m := 1169, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 13), .pdd (110) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 11), .pdd (295) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .pdd (268) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((5, 9), .pdd (729) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 10), .pdd (614) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 11), .pdd (540) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 12), .pdd (490) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 8), .pdd (1900) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 9), .pdd (1500) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 10), .pdd (1260) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 11), .pdd (1110) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 7), .pdd (6470) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 8), .pdd (4610) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 9), .pdd (3640) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 10), .pdd (3070) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 7), .pdd (15700) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 8), .pdd (11200) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 9), .pdd (8850) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 6), .pdd (39800) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 7), .pdd (23300) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 8), .pdd (16600) { m := 1168, r := 0, t := 1 } 584 0 0 1)
      ]
    },
    {
      lamPrev := 177340000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 3 / 200, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500],
        ds := [639 / 10000000, 8359 / 10000000, 4421 / 2500000, 23579 / 10000000, 31439 / 10000000, 41919 / 10000000, 13973 / 2500000, 74523 / 10000000, 19873 / 2000000],
        B' := 26941 / 50,
        cert := { m := 1077, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1082, r := 0, t := 1 }),
        ((2, 13), .pdd (447 / 5) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 10), .pdd (382) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 11), .pdd (291) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 12), .pdd (234) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 9), .pdd (1310) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 10), .pdd (923) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 11), .pdd (703) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((5, 8), .pdd (4700) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 9), .pdd (2970) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 10), .pdd (2090) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 11), .pdd (1590) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 12), .dmax { m := 1082, r := 0, t := 1 }),
        ((6, 7), .pdd (18800) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 8), .pdd (10100) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 9), .pdd (6380) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 10), .pdd (4500) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 11), .pdd (3420) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 6), .pdd (94800) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 7), .pdd (38000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 8), .pdd (20300) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 9), .pdd (12800) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 10), .pdd (9060) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 5), .pdd (810000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 6), .pdd (182000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 7), .pdd (72700) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 8), .pdd (38900) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 9), .pdd (24600) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 5), .pdd (1450000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 6), .pdd (324000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 7), .pdd (130000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((9, 8), .pdd (69500) { m := 1168, r := 0, t := 1 } 584 0 0 1)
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
        Rs := [1 / 306, 1 / 125, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 31 / 400],
        ds := [4271 / 100000000, 10663 / 50000000, 126487 / 100000000, 195537 / 100000000, 65179 / 25000000, 87991 / 25000000, 138111 / 25000000, 889511 / 100000000],
        B' := 13782 / 25,
        cert := { m := 1102, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (296 / 5) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 12), .pdd (150) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 13), .pdd (134) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 10), .pdd (443) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 11), .pdd (369) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .pdd (320) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((5, 9), .pdd (1370) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 10), .pdd (1080) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 11), .pdd (896) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 12), .dmax { m := 1082, r := 0, t := 1 }),
        ((6, 8), .pdd (4050) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 9), .pdd (2940) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 10), .pdd (2310) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 11), .pdd (1930) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 7), .pdd (12000) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 8), .pdd (7650) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 9), .pdd (5560) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 10), .pdd (4380) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 6), .pdd (37800) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 7), .pdd (19600) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 8), .pdd (12500) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((8, 9), .pdd (9090) { m := 1168, r := 0, t := 1 } 584 0 0 1)
      ]
    },
    {
      lamPrev := 2674100000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000],
        ds := [3609 / 10000000, 10451 / 10000000, 3459 / 2000000, 5907 / 2500000, 1969 / 625000, 21003 / 5000000, 7001 / 1250000, 37339 / 5000000],
        B' := 25681 / 50,
        cert := { m := 1027, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (122 / 25) { m := 1102, r := 0, t := 1 } 552 1 7 10),
        ((1, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1082, r := 0, t := 1 }),
        ((2, 12), .pdd (71 / 5) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((2, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 10), .pdd (197 / 5) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((3, 11), .pdd (188 / 5) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((3, 12), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 9), .pdd (101) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((4, 10), .pdd (951 / 10) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((4, 11), .pdd (909 / 10) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((4, 12), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((5, 8), .pdd (252) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((5, 9), .pdd (230) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((5, 10), .pdd (216) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((5, 11), .pdd (206) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((5, 12), .dmax { m := 1082, r := 0, t := 1 }),
        ((6, 7), .pdd (619) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((6, 8), .pdd (541) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((6, 9), .pdd (494) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((6, 10), .pdd (464) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((6, 11), .pdd (443) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((7, 6), .pdd (1530) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((7, 7), .pdd (1250) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((7, 8), .pdd (1090) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((7, 9), .pdd (995) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((7, 10), .pdd (934) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((8, 5), .pdd (4130) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((8, 6), .pdd (2940) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((8, 7), .pdd (2390) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((8, 8), .pdd (2090) { m := 1102, r := 0, t := 1 } 552 0 0 1),
        ((8, 9), .pdd (1910) { m := 1102, r := 0, t := 1 } 552 0 0 1)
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
        Rs := [7 / 2000, 3 / 200, 11 / 400, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000],
        ds := [4899 / 100000000, 85091 / 100000000, 37061 / 20000000, 123537 / 50000000, 329433 / 100000000, 87849 / 20000000, 29283 / 5000000],
        B' := 51489 / 100,
        cert := { m := 1029, r := 39 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1082, r := 0, t := 1 }),
        ((2, 13), .pdd (411 / 5) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 14), .pdd (143 / 2) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 10), .pdd (349) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 11), .pdd (269) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 12), .pdd (218) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 9), .pdd (1160) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 10), .pdd (828) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 11), .pdd (636) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .pdd (516) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((5, 8), .pdd (4100) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 9), .pdd (2630) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 10), .pdd (1880) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 11), .pdd (1440) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 12), .dmax { m := 1082, r := 0, t := 1 }),
        ((6, 7), .pdd (16100) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 8), .pdd (8800) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 9), .pdd (5650) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 10), .pdd (4030) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 11), .pdd (3100) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 6), .pdd (77300) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 7), .pdd (32500) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 8), .pdd (17700) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 9), .pdd (11400) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((7, 10), .pdd (8120) { m := 1168, r := 0, t := 1 } 584 0 0 1)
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
        Rs := [1 / 200, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000],
        ds := [999 / 10000000, 13009 / 10000000, 8673 / 5000000, 1207 / 500000, 8099 / 2500000, 8639 / 2000000],
        B' := 10253 / 20,
        cert := { m := 1025, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1082, r := 0, t := 1 }),
        ((2, 12), .pdd (157) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 13), .pdd (125) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 10), .pdd (742) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 11), .pdd (528) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 12), .pdd (402) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 9), .pdd (2750) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 10), .pdd (1790) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 11), .pdd (1280) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((5, 8), .pdd (10900) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 9), .pdd (6230) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 10), .pdd (4060) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 11), .pdd (2890) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 12), .dmax { m := 1082, r := 0, t := 1 }),
        ((6, 7), .pdd (49300) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 8), .pdd (23300) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 9), .pdd (13400) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 10), .pdd (8720) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((6, 11), .pdd (6220) { m := 1168, r := 0, t := 1 } 584 0 0 1)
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
        Rs := [9 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000],
        ds := [809 / 10000000, 13091 / 10000000, 3491 / 2000000, 1207 / 500000, 16427 / 5000000],
        B' := 53661 / 100,
        cert := { m := 1073, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1082, r := 0, t := 1 }),
        ((2, 12), .pdd (124) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 13), .pdd (102) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((2, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 10), .pdd (557) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 11), .pdd (409) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 12), .pdd (319) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((3, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 9), .pdd (1990) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 10), .pdd (1340) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 11), .pdd (987) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((4, 12), .dmax { m := 1082, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1082, r := 0, t := 1 }),
        ((5, 8), .pdd (7530) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 9), .pdd (4510) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 10), .pdd (3050) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 11), .pdd (2240) { m := 1168, r := 0, t := 1 } 584 0 0 1),
        ((5, 12), .dmax { m := 1082, r := 0, t := 1 })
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
    535 8 61 1000 modulus_seventeen_W_G primes_seventeen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_G.toFinset, q) = NQ_seventeen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_G_eq.symm)
  have hdvd : 12252240 * NQ_seventeen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 17) (M := 128)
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
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_17_w17_2_ok j hj1 hjle R hR0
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

def caps_17_w5_2_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (3, 160), (7, 250), (3, 80), (6, 125), (119, 2000), (9, 125), (343, 4000), (403, 4000), (47, 400), (547, 4000), (159, 1000), (93, 500), (11, 50), (213, 800), (0, 1)]
def caps_17_w5_2 : List ℚ := ratCapsToList caps_17_w5_2_pairs
theorem caps_17_w5_2_ok : checkRatCapsNat 17 128 5 2 caps_17_w5_2_pairs = true := by
  decide +kernel

def chain_17_G_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 3012825 / 479,
  Dcell := 2085,
  W_lo := 1 / 2,
  W_hi := 5 / 2,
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
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 127 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 148717 / 100000000, 19829 / 10000000, 264387 / 100000000, 352517 / 100000000, 470023 / 100000000, 313349 / 50000000, 417799 / 50000000],
        B' := 63821 / 100,
        cert := { m := 1276, r := 21 / 50, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (371 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .pdd (499 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (83 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (141 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (127 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (193 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (58 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (619 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (52 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (79 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (23 / 4) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (111 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (93 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (351 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (83 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (32) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (54 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (51 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 155510000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 69 / 2000, 6 / 125, 57 / 1000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 169653 / 10000000],
        B' := 24757 / 40,
        cert := { m := 1237, r := 17 / 20, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (5 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .pdd (313 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (161 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (87 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .pdd (563 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (171 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (122 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (697 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (941 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (4) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (31 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (177 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (63 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (501 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (873 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (27 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (193 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (933 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (193 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (67 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 5), .pdd (23 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 6), .pdd (31) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 16085000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 79 / 2000, 21 / 400, 123 / 2000, 157 / 2000, 83 / 1000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 13999 / 12500000, 149323 / 100000000, 99549 / 50000000, 33183 / 12500000, 11061 / 3125000, 3687 / 781250, 629249 / 100000000, 838999 / 100000000, 559333 / 50000000],
        B' := 120971 / 200,
        cert := { m := 1209, r := 71 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (231 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (257 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (319 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 10), .pdd (159 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (427 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (549 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (81 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (143 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (757 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (51 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (13) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 7), .pdd (499 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (771 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (109 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (72 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (193 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (109 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (84 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (119 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (63 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (49 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (86 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (133 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (75 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 5), .pdd (56 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (241 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (212 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (327 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 5), .pdd (16) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (172 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (121 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 3071800000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 23 / 1000, 9 / 250, 6 / 125, 119 / 2000, 9 / 125, 81 / 1000, 403 / 4000, 51 / 500, 123 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 38129 / 25000000, 40671 / 20000000, 13557 / 5000000, 4519 / 1250000, 482027 / 100000000, 642703 / 100000000, 428469 / 50000000, 142823 / 12500000, 1889811 / 100000000],
        B' := 14297 / 25,
        cert := { m := 1143, r := 19 / 25, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (53 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 11), .pdd (263 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (163 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (391 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (337 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (423 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (271 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (671 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (533 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (351 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (881 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (113 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (14) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 7), .pdd (194 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (11) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (72 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (181 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (116 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (959 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (15) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (106 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (279 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (35) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 5), .pdd (56 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (102 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (319 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (451 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (297 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 5), .pdd (82 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (149 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (93 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (329 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 4), .pdd (251 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 5), .pdd (58) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 6), .pdd (106) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 63486000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 3 / 160, 7 / 250, 3 / 80, 6 / 125, 119 / 2000, 9 / 125, 343 / 4000, 403 / 4000, 47 / 400, 547 / 4000],
        ds := [809 / 10000000, 13091 / 10000000, 3491 / 2000000, 24887 / 10000000, 35517 / 10000000, 11839 / 2500000, 31571 / 5000000, 8419 / 1000000, 56127 / 5000000, 149673 / 10000000, 49891 / 2500000],
        B' := 54011 / 100,
        cert := { m := 1080, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (27 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (151 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .pdd (333 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (529 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (611 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (693 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (23 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (127 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (73 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((8, 5), .pdd (961 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (119) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (141) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (163) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (182) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 4), .pdd (203) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 5), .pdd (263) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (326) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (387) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 4), .pdd (299) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 5), .pdd (388) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 6), .pdd (480) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 1511800000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 3 / 160, 7 / 250, 3 / 80, 6 / 125, 119 / 2000, 9 / 125, 343 / 4000, 403 / 4000, 47 / 400, 547 / 4000],
        ds := [3609 / 10000000, 10451 / 10000000, 3459 / 2000000, 24887 / 10000000, 35517 / 10000000, 11839 / 2500000, 31571 / 5000000, 8419 / 1000000, 56127 / 5000000, 149673 / 10000000, 49891 / 2500000],
        B' := 105879 / 200,
        cert := { m := 1058, r := 79 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (49 / 20) { m := 1080, r := 0, t := 1 } 541 0 0 1),
        ((1, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i0_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w5_2 chain_17_G_i0_r5 = true := by
  decide +kernel

def chain_17_G_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 124108160 / 501,
  Dcell := 64416,
  W_lo := 1 / 2,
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
        Rs := [1 / 306, 1 / 144, 27 / 2000, 47 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 7 / 100, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 13401 / 25000000, 122813 / 100000000, 163751 / 100000000, 43667 / 20000000, 145557 / 50000000, 48519 / 12500000, 517537 / 100000000, 13801 / 2000000],
        B' := 24697 / 40,
        cert := { m := 1234, r := 17 / 20, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (227 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .pdd (289 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (267 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (92 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .pdd (243 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (9 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (329 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (227 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (331 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (21 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (153 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (39 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (27 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (107 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (749 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (14) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (121 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (703 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (159 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (297 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (147 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (166 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 10575000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 79 / 2000, 13 / 250, 123 / 2000, 157 / 2000, 33 / 400, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 129587 / 100000000, 185489 / 100000000, 247319 / 100000000, 329759 / 100000000, 439679 / 100000000, 586239 / 100000000, 781653 / 100000000, 359739 / 25000000],
        B' := 581,
        cert := { m := 1162, r := 0, t := 1 }
      },
      closures := [
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 12), .pdd (141 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (87 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 10), .pdd (89 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (473 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (603 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (201 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (603 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (847 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (113 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (143 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 7), .pdd (101 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (39 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (117 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (82 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (109 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (54 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (167 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (251 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (176 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (97 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (171 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (132 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (198 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 5), .pdd (113 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (243 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (429 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (331 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 5), .pdd (79 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (34) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (599 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 145610000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 2 / 125, 7 / 250, 3 / 80, 6 / 125, 119 / 2000, 9 / 125, 343 / 4000, 403 / 4000, 47 / 400],
        ds := [4271 / 100000000, 49059 / 50000000, 39433 / 20000000, 262887 / 100000000, 89483 / 25000000, 477243 / 100000000, 159081 / 25000000, 53027 / 6250000, 1131243 / 100000000, 60333 / 4000000],
        B' := 10881 / 20,
        cert := { m := 1088, r := 1 / 10, t := 2 }
      },
      closures := [
        ((2, 12), .pdd (243 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (69 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .pdd (31 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (102 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (483 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (279 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (801 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (977 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (58 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (67 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (141 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (177 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (108 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (51 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((6, 7), .pdd (47 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (289 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (363 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (443 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (262 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (35) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (91 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (559 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (351 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (857 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 5), .pdd (451 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (317 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (412 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (101) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (127) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 5), .pdd (773 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (109) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (141) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (174) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 4), .pdd (789 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 5), .pdd (124) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (174) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (226) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 1884700000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 3 / 160, 7 / 250, 3 / 80, 6 / 125, 119 / 2000, 9 / 125, 343 / 4000, 403 / 4000, 47 / 400],
        ds := [3609 / 10000000, 10451 / 10000000, 3459 / 2000000, 24887 / 10000000, 35793 / 10000000, 11931 / 2500000, 3977 / 625000, 84843 / 10000000, 28281 / 2500000, 9427 / 625000],
        B' := 10539 / 20,
        cert := { m := 1053, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (62 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((1, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (32 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i0_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w5_2 chain_17_G_i0_r6 = true := by
  decide +kernel

def chain_17_G_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 1 / 2,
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
        Rs := [1 / 306, 7 / 1000, 33 / 2000, 53 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 13 / 200, 157 / 2000],
        ds := [4271 / 100000000, 7663 / 50000000, 89291 / 100000000, 40991 / 25000000, 218619 / 100000000, 72873 / 25000000, 24291 / 6250000, 8097 / 1562500, 387411 / 50000000],
        B' := 23201 / 40,
        cert := { m := 1160, r := 1 / 20, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (201 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (121 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (153 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 10), .pdd (299 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (103 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (27 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 9), .pdd (397 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (583 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (803 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (21 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (533 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (427 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (25 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (173 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (139 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (101 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (81 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (237 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (699 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (149 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (27) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (433 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (121 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (257 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (467 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 101390000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 9 / 500, 7 / 250, 3 / 80, 6 / 125, 119 / 2000, 9 / 125, 343 / 4000, 403 / 4000],
        ds := [4899 / 100000000, 124687 / 100000000, 183981 / 100000000, 1991 / 800000, 44883 / 12500000, 96839 / 20000000, 322797 / 50000000, 860793 / 100000000, 45909 / 4000000],
        B' := 106171 / 200,
        cert := { m := 1061, r := 71 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (243 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (137 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .pdd (61 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (449 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (527 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (121 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (891 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (107 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (63 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (29 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (157 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (98 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (237 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (139 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((6, 7), .pdd (243 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (161 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (202 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (244 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (286 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (337 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (471 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (623 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (781 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (471 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 5), .pdd (431 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (61) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (853 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (113) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (142) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 5), .pdd (369 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (104) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (146) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (193) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i0_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w5_2 chain_17_G_i0_r7 = true := by
  decide +kernel

def chain_17_G_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 1 / 2,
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
        Rs := [1 / 306, 9 / 1000, 39 / 2000, 31 / 1000, 91 / 2000, 23 / 400, 31 / 500, 157 / 2000],
        ds := [4271 / 100000000, 9 / 32000, 14961 / 12500000, 213741 / 100000000, 71247 / 25000000, 23749 / 6250000, 253323 / 50000000, 927207 / 100000000],
        B' := 109523 / 200,
        cert := { m := 1095, r := 23 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (217 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 12), .pdd (337 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (409 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 10), .pdd (22 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (287 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (719 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (101 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (119 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (817 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (53 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (133 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 7), .pdd (5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (813 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (12) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (82 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (107 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (689 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (13) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (211 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (311 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (427 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (111 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (209 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (34) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (50) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 1737600000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 3 / 160, 7 / 250, 3 / 80, 6 / 125, 119 / 2000, 9 / 125, 343 / 4000],
        ds := [3609 / 10000000, 10451 / 10000000, 3459 / 2000000, 24887 / 10000000, 17953 / 5000000, 307 / 62500, 32747 / 5000000, 43663 / 5000000],
        B' := 20323 / 40,
        cert := { m := 1016, r := 3 / 20, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (62 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((1, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (32 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (149 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (78 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (337 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (178 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (187 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (70) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (743 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (157 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (413 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((6, 7), .pdd (135) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (144) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (153) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (161) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (170) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (242) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (260) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (278) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (295) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (312) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 5), .pdd (410) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (440) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (472) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (504) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (536) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i0_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w5_2 chain_17_G_i0_r8 = true := by
  decide +kernel

def chain_17_G_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 1 / 2,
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
        Rs := [1 / 306, 3 / 200, 7 / 250, 3 / 80, 6 / 125, 119 / 2000, 9 / 125],
        ds := [4271 / 100000000, 85719 / 100000000, 10113 / 5000000, 3371 / 1250000, 179787 / 50000000, 15427 / 3125000, 658219 / 100000000],
        B' := 51177 / 100,
        cert := { m := 1023, r := 27 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (63 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .pdd (57 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (341 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (41 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (24 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (138 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (164 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (204 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (981 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (23 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (111 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (29 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (18) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (108 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((6, 7), .pdd (82 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (114 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (297 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (37) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (89 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (104 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (317 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (441 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (115 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (143 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i0_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w5_2 chain_17_G_i0_r9 = true := by
  decide +kernel

def chain_17_G_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 476003003915300 / 347,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 5 / 2,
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
        Rs := [1 / 200, 3 / 160, 7 / 250, 3 / 80, 6 / 125, 119 / 2000],
        ds := [999 / 10000000, 13009 / 10000000, 8673 / 5000000, 24887 / 10000000, 17953 / 5000000, 9889 / 2000000],
        B' := 12759 / 25,
        cert := { m := 1020, r := 18 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (41 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (361 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (197 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (749 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (419 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (37 / 4) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (157 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (179 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (201 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (297 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (347 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (79 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (221 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((6, 7), .pdd (101 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (61) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (713 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (813 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (91) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i0_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w5_2 chain_17_G_i0_r10 = true := by
  decide +kernel

def chain_17_G_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 792366242632474960 / 179,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 5 / 2,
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
        Rs := [9 / 2000, 3 / 160, 7 / 250, 3 / 80, 6 / 125],
        ds := [809 / 10000000, 13091 / 10000000, 3491 / 2000000, 24887 / 10000000, 17953 / 5000000],
        B' := 53559 / 100,
        cert := { m := 1071, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (141 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (313 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .pdd (69 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (111 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (639 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (721 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (113 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (133 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (153 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (102 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (249 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (293 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (337 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 20748000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 3 / 160, 7 / 250, 3 / 80, 6 / 125],
        ds := [3609 / 10000000, 10451 / 10000000, 3459 / 2000000, 24887 / 10000000, 17953 / 5000000],
        B' := 4199 / 8,
        cert := { m := 1049, r := 3 / 4, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i0_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w5_2 chain_17_G_i0_r11 = true := by
  decide +kernel

def caps_17_w9_2_pairs : List (ℕ × ℕ) :=
  [(19, 2000), (3, 160), (7, 250), (149, 4000), (47, 1000), (229, 4000), (11, 160), (163, 2000), (12, 125), (14, 125), (521, 4000), (607, 4000), (711, 4000), (211, 1000), (1027, 4000), (0, 1)]
def caps_17_w9_2 : List ℚ := ratCapsToList caps_17_w9_2_pairs
theorem caps_17_w9_2_ok : checkRatCapsNat 17 128 9 2 caps_17_w9_2_pairs = true := by
  decide +kernel

def chain_17_G_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 241026000 / 54977,
  Dcell := 2085,
  W_lo := 5 / 2,
  W_hi := 9 / 2,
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
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 127 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 148717 / 100000000, 19829 / 10000000, 264387 / 100000000, 352517 / 100000000, 470023 / 100000000, 313349 / 50000000, 417799 / 50000000],
        B' := 127029 / 200,
        cert := { m := 1270, r := 29 / 100, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (371 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .pdd (499 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (83 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (141 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (127 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (193 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (58 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (619 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (52 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (79 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (23 / 4) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (111 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (93 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (351 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (83 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (32) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (54 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (51 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 155510000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 69 / 2000, 6 / 125, 57 / 1000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 169653 / 10000000],
        B' := 30793 / 50,
        cert := { m := 1231, r := 18 / 25, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (5 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .pdd (313 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (161 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (87 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .pdd (563 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (171 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (122 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (697 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (941 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (4) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (31 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (177 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (63 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (501 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (873 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (27 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (193 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (933 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (193 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (67 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 5), .pdd (23 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 6), .pdd (31) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 16085000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 79 / 2000, 21 / 400, 123 / 2000, 157 / 2000, 83 / 1000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 13999 / 12500000, 149323 / 100000000, 99549 / 50000000, 33183 / 12500000, 11061 / 3125000, 3687 / 781250, 629249 / 100000000, 838999 / 100000000, 559333 / 50000000],
        B' := 120357 / 200,
        cert := { m := 1203, r := 57 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (231 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (257 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (319 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 10), .pdd (159 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (427 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (549 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (81 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (143 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (757 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (51 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (13) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 7), .pdd (499 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (771 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (109 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (72 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (193 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (109 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (84 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (119 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (63 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (49 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (86 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (133 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (75 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 5), .pdd (56 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (241 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (212 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (327 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 5), .pdd (16) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (172 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (121 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 3071800000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 23 / 1000, 9 / 250, 47 / 1000, 229 / 4000, 11 / 160, 81 / 1000, 12 / 125, 51 / 500, 123 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 38129 / 25000000, 40671 / 20000000, 13557 / 5000000, 4519 / 1250000, 482027 / 100000000, 642703 / 100000000, 428469 / 50000000, 142823 / 12500000, 1889811 / 100000000],
        B' := 113763 / 200,
        cert := { m := 1137, r := 63 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (53 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 11), .pdd (263 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (163 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (391 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (337 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (423 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (271 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (671 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (553 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (729 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (457 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (117 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (29 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 7), .pdd (841 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (119 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (157 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (98 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (126 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (107 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (237 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (313 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (196 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 5), .pdd (56 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (102 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (319 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (451 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (297 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 5), .pdd (19) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (347 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (271 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (383 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 4), .pdd (251 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 5), .pdd (58) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 6), .pdd (106) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 63486000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 11 / 160, 163 / 2000, 12 / 125, 14 / 125, 521 / 4000],
        ds := [809 / 10000000, 13091 / 10000000, 3491 / 2000000, 11999 / 5000000, 15999 / 5000000, 5333 / 1250000, 28443 / 5000000, 75849 / 10000000, 101133 / 10000000, 26969 / 2000000, 89897 / 5000000],
        B' := 13589 / 25,
        cert := { m := 1087, r := 3 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (27 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (151 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .pdd (333 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (529 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (611 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (693 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (58 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (64 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (74 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((8, 5), .pdd (111) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (137) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (163) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (187) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (210) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 4), .pdd (240) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 5), .pdd (311) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (386) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (458) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 4), .pdd (361) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 5), .pdd (468) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 6), .pdd (580) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 3254300000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 11 / 160, 163 / 2000, 12 / 125, 14 / 125, 521 / 4000],
        ds := [3609 / 10000000, 10451 / 10000000, 3459 / 2000000, 11999 / 5000000, 15999 / 5000000, 5333 / 1250000, 28443 / 5000000, 75849 / 10000000, 101133 / 10000000, 26969 / 2000000, 89897 / 5000000],
        B' := 13321 / 25,
        cert := { m := 1065, r := 17 / 25, t := 8 }
      },
      closures := [
        ((1, 14), .pdd (223 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((1, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i1_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w9_2 chain_17_G_i1_r5 = true := by
  decide +kernel

def chain_17_G_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 219014400 / 1043,
  Dcell := 64416,
  W_lo := 5 / 2,
  W_hi := 9 / 2,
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
        Rs := [1 / 306, 1 / 144, 27 / 2000, 47 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 7 / 100, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 13401 / 25000000, 122813 / 100000000, 163751 / 100000000, 43667 / 20000000, 145557 / 50000000, 48519 / 12500000, 517537 / 100000000, 13801 / 2000000],
        B' := 30801 / 50,
        cert := { m := 1232, r := 1 / 25, t := 2 }
      },
      closures := [
        ((3, 13), .pdd (227 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .pdd (289 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (267 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (92 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .pdd (243 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (9 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (329 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (227 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (331 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (21 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (153 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (39 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (27 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (107 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (749 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (14) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (121 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (703 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (159 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (297 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (147 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (166 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 10575000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 79 / 2000, 13 / 250, 123 / 2000, 157 / 2000, 33 / 400, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 129587 / 100000000, 185489 / 100000000, 247319 / 100000000, 329759 / 100000000, 439679 / 100000000, 586239 / 100000000, 781653 / 100000000, 359739 / 25000000],
        B' := 115919 / 200,
        cert := { m := 1159, r := 19 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 12), .pdd (141 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (87 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 10), .pdd (89 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (473 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (603 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (201 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (603 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (847 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (113 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (143 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 7), .pdd (101 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (39 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (117 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (82 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (109 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (54 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (167 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (251 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (176 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (97 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (171 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (132 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (198 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 5), .pdd (113 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (243 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (429 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (331 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 5), .pdd (79 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (34) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (599 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 145610000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 2 / 125, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 11 / 160, 163 / 2000, 12 / 125, 14 / 125],
        ds := [4271 / 100000000, 49059 / 50000000, 182253 / 100000000, 48601 / 20000000, 324007 / 100000000, 43201 / 10000000, 288007 / 50000000, 768019 / 100000000, 512013 / 50000000, 170671 / 12500000],
        B' := 27453 / 50,
        cert := { m := 1098, r := 3 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (243 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (69 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .pdd (31 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (102 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (483 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (279 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (809 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (493 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (117 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (27 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (73 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (183 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (112 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (132 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((6, 7), .pdd (51 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (157 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (197 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (481 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (284 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (196 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (509 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (313 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (393 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (959 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 5), .pdd (52) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (731 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (951 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (117) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (147) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 5), .pdd (90) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (126) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (164) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (202) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 4), .pdd (933 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 5), .pdd (146) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (205) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (267) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 4008800000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 11 / 160, 163 / 2000, 12 / 125, 14 / 125],
        ds := [3609 / 10000000, 10451 / 10000000, 3459 / 2000000, 1207 / 500000, 16101 / 5000000, 5367 / 1250000, 57249 / 10000000, 76333 / 10000000, 50889 / 5000000, 27141 / 2000000],
        B' := 106239 / 200,
        cert := { m := 1062, r := 39 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (53 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((1, 15), .pdd (223 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (531 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (563 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i1_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w9_2 chain_17_G_i1_r6 = true := by
  decide +kernel

def chain_17_G_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 11169734400 / 2347,
  Dcell := 966240,
  W_lo := 5 / 2,
  W_hi := 9 / 2,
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
        Rs := [1 / 306, 7 / 1000, 33 / 2000, 53 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 13 / 200, 157 / 2000],
        ds := [4271 / 100000000, 7663 / 50000000, 89291 / 100000000, 40991 / 25000000, 218619 / 100000000, 72873 / 25000000, 24291 / 6250000, 8097 / 1562500, 387411 / 50000000],
        B' := 23201 / 40,
        cert := { m := 1160, r := 1 / 20, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (201 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (121 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (153 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 10), .pdd (299 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (103 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (27 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 9), .pdd (397 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (583 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (803 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (21 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (533 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (427 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (25 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (173 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (139 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (101 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (81 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (237 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (699 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (149 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (27) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (433 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (121 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (257 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (467 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 101390000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 9 / 500, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 11 / 160, 163 / 2000, 12 / 125],
        ds := [4899 / 100000000, 124687 / 100000000, 91129 / 50000000, 243011 / 100000000, 64803 / 20000000, 21601 / 5000000, 115349 / 20000000, 384497 / 50000000, 1029397 / 100000000],
        B' := 26791 / 50,
        cert := { m := 1071, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (243 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (137 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .pdd (61 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (449 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (527 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (121 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (899 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (109 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (127 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (163 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (102 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (123 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (144 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((6, 7), .pdd (132 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (349 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (219 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (529 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (62) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (377 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (527 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (697 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (175 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (106) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 5), .pdd (497 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (352 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (492 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (130) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (163) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 5), .pdd (859 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (122) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (170) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (225) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 558840000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 11 / 160, 163 / 2000, 12 / 125],
        ds := [3609 / 10000000, 10451 / 10000000, 3459 / 2000000, 1207 / 500000, 8099 / 2500000, 8639 / 2000000, 28837 / 5000000, 76899 / 10000000, 102939 / 10000000],
        B' := 10417 / 20,
        cert := { m := 1041, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (54 / 25) { m := 1071, r := 0, t := 1 } 536 0 0 1),
        ((1, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (271 / 50) { m := 1071, r := 0, t := 1 } 536 0 0 1),
        ((2, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i1_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w9_2 chain_17_G_i1_r7 = true := by
  decide +kernel

def chain_17_G_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 157003671700 / 911,
  Dcell := 27163265,
  W_lo := 5 / 2,
  W_hi := 9 / 2,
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
        Rs := [1 / 306, 9 / 1000, 39 / 2000, 31 / 1000, 91 / 2000, 229 / 4000, 31 / 500, 157 / 2000],
        ds := [4271 / 100000000, 9 / 32000, 14961 / 12500000, 213741 / 100000000, 71247 / 25000000, 23749 / 6250000, 253323 / 50000000, 927207 / 100000000],
        B' := 109523 / 200,
        cert := { m := 1095, r := 23 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (217 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 12), .pdd (337 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (409 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 10), .pdd (22 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (287 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (719 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (101 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (119 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (817 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (53 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (133 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 7), .pdd (126 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (821 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (121 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (83 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (108 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (689 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (13) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (211 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (311 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (427 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (111 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (209 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (34) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (50) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 1737600000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 11 / 160, 163 / 2000],
        ds := [3609 / 10000000, 10451 / 10000000, 3459 / 2000000, 1207 / 500000, 8099 / 2500000, 8639 / 2000000, 28837 / 5000000, 76899 / 10000000],
        B' := 102493 / 200,
        cert := { m := 1024, r := 93 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (62 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((1, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (32 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (149 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (78 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (34) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (359 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (189 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (363 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (771 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (163 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (857 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((7, 6), .pdd (272) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (292) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (312) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (331) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (349) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 5), .pdd (473) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (507) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (544) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (582) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (618) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i1_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w9_2 chain_17_G_i1_r8 = true := by
  decide +kernel

def chain_17_G_i1_r9 : WIntervalChainRat := {
  r := 9,
  X := 87224261300 / 23,
  Dcell := 461775501,
  W_lo := 5 / 2,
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
        Rs := [1 / 306, 3 / 200, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 11 / 160],
        ds := [4271 / 100000000, 85719 / 100000000, 186729 / 100000000, 62243 / 25000000, 331963 / 100000000, 221309 / 50000000, 295079 / 50000000],
        B' := 103133 / 200,
        cert := { m := 1031, r := 33 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (63 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .pdd (57 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (341 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (41 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (24 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (138 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (331 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (206 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (99 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (58 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (23 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (15) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (187 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (45 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((6, 7), .pdd (89 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (247 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (323 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (401 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (483 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (233 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (71 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (247 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (322 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (801 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i1_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w9_2 chain_17_G_i1_r9 = true := by
  decide +kernel

def chain_17_G_i1_r10 : WIntervalChainRat := {
  r := 10,
  X := 1904012015661200 / 6139,
  Dcell := 16470692177,
  W_lo := 5 / 2,
  W_hi := 9 / 2,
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
        Rs := [1 / 200, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000],
        ds := [999 / 10000000, 13009 / 10000000, 8673 / 5000000, 1207 / 500000, 8099 / 2500000, 8639 / 2000000],
        B' := 100001 / 200,
        cert := { m := 1000, r := 1 / 100, t := 2 }
      },
      closures := [
        ((1, 15), .pdd (41 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (361 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (197 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (749 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (419 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (37 / 4) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (159 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (181 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (101 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (154 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (36) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (41) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (459 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((6, 7), .pdd (274 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (331 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (773 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (881 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (493 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i1_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w9_2 chain_17_G_i1_r10 = true := by
  decide +kernel

def chain_17_G_i1_r11 : WIntervalChainRat := {
  r := 11,
  X := 3961831213162374800 / 3959,
  Dcell := 34271896307633,
  W_lo := 5 / 2,
  W_hi := 9 / 2,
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
        Rs := [9 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000],
        ds := [809 / 10000000, 13091 / 10000000, 3491 / 2000000, 1207 / 500000, 16427 / 5000000],
        B' := 104793 / 200,
        cert := { m := 1047, r := 93 / 100, t := 8 }
      },
      closures := [
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (141 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (313 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .pdd (69 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (111 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (639 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (721 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (57 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (67 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (77 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (106 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (129 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (152 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (35) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i1_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w9_2 chain_17_G_i1_r11 = true := by
  decide +kernel

def chain_17_G_i2_r5 : WIntervalChainRat := {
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
        Rs := [1 / 306, 1 / 144, 1 / 90, 39 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 127 / 2000, 157 / 2000, 11 / 126],
        ds := [4271 / 100000000, 1877 / 12500000, 30089 / 100000000, 102707 / 100000000, 148717 / 100000000, 19829 / 10000000, 264387 / 100000000, 352517 / 100000000, 470023 / 100000000, 313349 / 50000000, 417799 / 50000000],
        B' := 24913 / 40,
        cert := { m := 1245, r := 13 / 20, t := 6 }
      },
      closures := [
        ((4, 12), .pdd (371 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .pdd (499 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (83 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (141 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (127 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (193 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (58 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (619 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (52 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (79 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (23 / 4) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (111 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (93 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (351 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (83 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (32) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (54 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (51 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 155510000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 1 / 144, 3 / 200, 49 / 2000, 69 / 2000, 6 / 125, 57 / 1000, 123 / 2000, 157 / 2000, 157 / 2000, 51 / 500],
        ds := [4271 / 100000000, 1877 / 12500000, 35351 / 50000000, 24387 / 20000000, 8129 / 5000000, 108387 / 50000000, 36129 / 12500000, 385377 / 100000000, 513837 / 100000000, 685117 / 100000000, 169653 / 10000000],
        B' := 30177 / 50,
        cert := { m := 1207, r := 2 / 25, t := 2 }
      },
      closures := [
        ((3, 13), .pdd (5 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .pdd (313 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (161 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (87 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .pdd (563 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (171 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (122 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (697 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (941 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (4) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (31 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (177 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (63 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (501 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (873 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (27 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (193 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (933 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (193 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (67 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 5), .pdd (23 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 6), .pdd (31) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 16085000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 79 / 2000, 21 / 400, 123 / 2000, 157 / 2000, 83 / 1000, 51 / 500, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 13999 / 12500000, 149323 / 100000000, 99549 / 50000000, 33183 / 12500000, 11061 / 3125000, 3687 / 781250, 629249 / 100000000, 838999 / 100000000, 559333 / 50000000],
        B' := 58947 / 100,
        cert := { m := 1178, r := 47 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (231 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (257 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (319 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 10), .pdd (159 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (427 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (549 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (81 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (143 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (757 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (51 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (13) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 7), .pdd (499 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (771 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (109 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (72 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (193 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (109 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (84 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (119 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (63 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (49 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (86 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (133 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (75 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 5), .pdd (56 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (241 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (212 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (327 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 5), .pdd (16) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (172 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (121 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 3071800000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 11 / 1000, 23 / 1000, 9 / 250, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 51 / 500, 123 / 1000],
        ds := [4271 / 100000000, 44123 / 100000000, 38129 / 25000000, 40671 / 20000000, 13557 / 5000000, 4519 / 1250000, 482027 / 100000000, 642703 / 100000000, 428469 / 50000000, 142823 / 12500000, 1889811 / 100000000],
        B' := 111299 / 200,
        cert := { m := 1112, r := 99 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (53 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 11), .pdd (263 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (163 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (391 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (337 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (423 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (271 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (671 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (553 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (729 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (457 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (117 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (29 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 7), .pdd (841 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (119 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (157 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (98 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (126 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (54 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (169 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (239 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (63 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (79 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 5), .pdd (57 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (104 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (65 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (459 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (302 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 5), .pdd (203 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (37) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (579 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (409 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 4), .pdd (251 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 5), .pdd (58) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 6), .pdd (106) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 63486000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000, 253 / 2000],
        ds := [809 / 10000000, 6357 / 5000000, 2119 / 1250000, 22603 / 10000000, 15069 / 5000000, 5023 / 1250000, 53579 / 10000000, 71439 / 10000000, 95253 / 10000000, 25401 / 2000000, 8467 / 500000],
        B' := 53581 / 100,
        cert := { m := 1071, r := 31 / 50, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (27 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (151 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .pdd (333 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (529 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (611 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (693 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (58 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (64 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (74 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((10, 4), .pdd (262) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 5), .pdd (339) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (421) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (500) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 4), .pdd (403) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 5), .pdd (523) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((11, 6), .pdd (649) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 5571000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000, 253 / 2000],
        ds := [2559 / 10000000, 11501 / 10000000, 8469 / 5000000, 2823 / 1250000, 941 / 312500, 803 / 200000, 26767 / 5000000, 71379 / 10000000, 23793 / 2500000, 7931 / 625000, 33839 / 2000000],
        B' := 26347 / 50,
        cert := { m := 1053, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (143 / 100) { m := 1071, r := 0, t := 1 } 536 0 0 1),
        ((1, 15), .pdd (39 / 25) { m := 1071, r := 0, t := 1 } 536 0 0 1),
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i2_r5_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w17_2 chain_17_G_i2_r5 = true := by
  decide +kernel

def chain_17_G_i2_r6 : WIntervalChainRat := {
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
        Rs := [1 / 306, 1 / 144, 27 / 2000, 47 / 2000, 31 / 1000, 39 / 1000, 49 / 1000, 123 / 2000, 7 / 100, 157 / 2000],
        ds := [4271 / 100000000, 1877 / 12500000, 13401 / 25000000, 122813 / 100000000, 163751 / 100000000, 43667 / 20000000, 145557 / 50000000, 48519 / 12500000, 517537 / 100000000, 13801 / 2000000],
        B' := 30293 / 50,
        cert := { m := 1211, r := 18 / 25, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (227 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .pdd (289 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (267 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (92 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .pdd (243 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (9 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (329 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (227 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (331 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (21 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (153 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (39 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (27 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (107 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (749 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (14) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (121 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (703 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (159 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (297 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (147 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (166 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 10575000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 3 / 400, 39 / 2000, 31 / 1000, 79 / 2000, 13 / 250, 123 / 2000, 157 / 2000, 33 / 400, 51 / 500],
        ds := [4271 / 100000000, 9113 / 50000000, 129587 / 100000000, 185489 / 100000000, 247319 / 100000000, 329759 / 100000000, 439679 / 100000000, 586239 / 100000000, 781653 / 100000000, 359739 / 25000000],
        B' := 113887 / 200,
        cert := { m := 1138, r := 87 / 100, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 12), .pdd (141 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (87 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 10), .pdd (89 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (473 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (603 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (201 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (603 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (847 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (113 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (143 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 7), .pdd (101 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (39 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (117 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (82 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (109 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (54 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (167 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (251 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (176 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (97 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (171 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (132 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (198 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 5), .pdd (113 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (243 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (429 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (331 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 5), .pdd (79 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (34) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (599 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 145610000000000000000000000000000,
      nextRow := {
        Rs := [1 / 306, 2 / 125, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000],
        ds := [4271 / 100000000, 49059 / 50000000, 173229 / 100000000, 230973 / 100000000, 76991 / 25000000, 410619 / 100000000, 136873 / 25000000, 72999 / 10000000, 973321 / 100000000, 648881 / 50000000],
        B' := 10847 / 20,
        cert := { m := 1084, r := 7 / 10, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (243 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (69 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .pdd (31 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (102 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (483 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (279 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (809 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (493 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (117 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (27 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (73 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (183 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (112 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (132 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((6, 7), .pdd (51 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (157 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (197 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (481 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (284 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (79 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (257 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (316 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (793 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (484 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 5), .pdd (539 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (757 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (492 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (121) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (152) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 5), .pdd (961 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (135) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (176) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (216) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 4), .pdd (102) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 5), .pdd (159) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 6), .pdd (224) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((10, 7), .pdd (291) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 6018000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500, 437 / 4000],
        ds := [2249 / 10000000, 11811 / 10000000, 859 / 500000, 22907 / 10000000, 30543 / 10000000, 1629 / 400000, 543 / 100000, 72401 / 10000000, 19307 / 2000000, 64357 / 5000000],
        B' := 105443 / 200,
        cert := { m := 1054, r := 43 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (56 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (24 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (513 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i2_r6_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w17_2 chain_17_G_i2_r6 = true := by
  decide +kernel

def chain_17_G_i2_r7 : WIntervalChainRat := {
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
        Rs := [1 / 306, 7 / 1000, 33 / 2000, 53 / 2000, 39 / 1000, 49 / 1000, 123 / 2000, 13 / 200, 157 / 2000],
        ds := [4271 / 100000000, 7663 / 50000000, 89291 / 100000000, 40991 / 25000000, 218619 / 100000000, 72873 / 25000000, 24291 / 6250000, 8097 / 1562500, 387411 / 50000000],
        B' := 14306 / 25,
        cert := { m := 1144, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (201 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (121 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (153 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 10), .pdd (299 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (103 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (27 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 9), .pdd (397 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (583 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (803 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (21 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (533 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (427 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (25 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (173 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (139 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (101 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (81 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (237 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (699 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (149 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (27) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (433 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (121 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (257 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (467 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 101390000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 9 / 500, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000, 47 / 500],
        ds := [4899 / 100000000, 124687 / 100000000, 174813 / 100000000, 46617 / 20000000, 310781 / 100000000, 663 / 160000, 552501 / 100000000, 736669 / 100000000, 491113 / 50000000],
        B' := 26529 / 50,
        cert := { m := 1061, r := 4 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (243 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (137 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .pdd (61 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (449 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (527 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (121 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (899 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (109 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (127 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (163 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (102 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (123 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (144 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((6, 7), .pdd (132 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (349 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (219 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (529 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (62) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (38) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (266 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (703 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (441 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (106) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 5), .pdd (257 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (364 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (102) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (135) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (169) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 5), .pdd (459 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 6), .pdd (130) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 7), .pdd (182) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((9, 8), .pdd (240) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i2_r7_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w17_2 chain_17_G_i2_r7 = true := by
  decide +kernel

def chain_17_G_i2_r8 : WIntervalChainRat := {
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
        Rs := [1 / 306, 9 / 1000, 39 / 2000, 31 / 1000, 91 / 2000, 229 / 4000, 31 / 500, 157 / 2000],
        ds := [4271 / 100000000, 9 / 32000, 14961 / 12500000, 213741 / 100000000, 71247 / 25000000, 23749 / 6250000, 253323 / 50000000, 927207 / 100000000],
        B' := 13589 / 25,
        cert := { m := 1087, r := 3 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (217 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 12), .pdd (337 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (409 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 10), .pdd (22 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (287 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (719 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (101 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (119 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (817 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (53 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .pdd (133 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 7), .pdd (126 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (821 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (121 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (83 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (108 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (689 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (13) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (211 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (311 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (427 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (111 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (209 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (34) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (50) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    },
    {
      lamPrev := 1737600000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000, 161 / 2000],
        ds := [3609 / 10000000, 10451 / 10000000, 3459 / 2000000, 5907 / 2500000, 1969 / 625000, 21003 / 5000000, 7001 / 1250000, 37339 / 5000000],
        B' := 101913 / 200,
        cert := { m := 1019, r := 13 / 100, t := 2 }
      },
      closures := [
        ((1, 14), .pdd (62 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((1, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (32 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (149 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (78 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (34) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (359 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (189 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (363 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (771 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (163 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (857 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((7, 6), .pdd (274) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (294) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (314) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (334) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (353) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 5), .pdd (489) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 6), .pdd (525) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 7), .pdd (563) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 8), .pdd (602) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((8, 9), .pdd (639) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i2_r8_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w17_2 chain_17_G_i2_r8 = true := by
  decide +kernel

def chain_17_G_i2_r9 : WIntervalChainRat := {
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
        Rs := [1 / 306, 3 / 200, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000, 137 / 2000],
        ds := [4271 / 100000000, 85719 / 100000000, 37061 / 20000000, 123537 / 50000000, 329433 / 100000000, 87849 / 20000000, 29283 / 5000000],
        B' := 102737 / 200,
        cert := { m := 1027, r := 37 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (63 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .pdd (57 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (341 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (41 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (24 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .pdd (138 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (331 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (206 / 25) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (99 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .pdd (58 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (23 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (15) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (187 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (45 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((6, 7), .pdd (89 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (247 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (323 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (401 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (483 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 6), .pdd (47 / 2) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 7), .pdd (359 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 8), .pdd (249 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 9), .pdd (65) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((7, 10), .pdd (404 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i2_r9_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w17_2 chain_17_G_i2_r9 = true := by
  decide +kernel

def chain_17_G_i2_r10 : WIntervalChainRat := {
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
        Rs := [1 / 200, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000, 229 / 4000],
        ds := [999 / 10000000, 13009 / 10000000, 8673 / 5000000, 1207 / 500000, 8099 / 2500000, 8639 / 2000000],
        B' := 3955 / 8,
        cert := { m := 988, r := 3 / 4, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (41 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (361 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (197 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (749 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (419 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (37 / 4) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (159 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (181 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (101 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (154 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (36) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (41) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (459 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((6, 7), .pdd (274 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 8), .pdd (331 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 9), .pdd (773 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 10), .pdd (881 / 10) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((6, 11), .pdd (493 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1)
      ]
    }
  ]
}

theorem chain_17_G_i2_r10_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w17_2 chain_17_G_i2_r10 = true := by
  decide +kernel

def chain_17_G_i2_r11 : WIntervalChainRat := {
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
        Rs := [9 / 2000, 3 / 160, 7 / 250, 149 / 4000, 47 / 1000],
        ds := [809 / 10000000, 13091 / 10000000, 3491 / 2000000, 1207 / 500000, 16427 / 5000000],
        B' := 103667 / 200,
        cert := { m := 1036, r := 67 / 100, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1069, r := 0, t := 1 }),
        ((2, 12), .pdd (141 / 50) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 13), .pdd (313 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 14), .pdd (69 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((2, 15), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 10), .pdd (111 / 20) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 11), .pdd (639 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 12), .pdd (721 / 100) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((3, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 9), .pdd (57 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 10), .pdd (67 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 11), .pdd (77 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((4, 12), .dmax { m := 1069, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1069, r := 0, t := 1 }),
        ((5, 8), .pdd (106 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 9), .pdd (129 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 10), .pdd (152 / 5) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 11), .pdd (35) { m := 1082, r := 0, t := 1 } 541 0 0 1),
        ((5, 12), .dmax { m := 1069, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_17_G_i2_r11_ok :
    checkWIntervalChainRat 17 (GcdShiftGen.dmaxTable 17) StagedCells.sharpM_17 NQ_seventeen_W_G facsBase17
      B_tgt_seventeen_W_G (some B_mid2_seventeen_W_G) caps_17_w17_2 chain_17_G_i2_r11 = true := by
  decide +kernel

private def Wlo_17_G (iv : Fin 3) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | 1 => 5 / 2
  | _ => 9 / 2

private def Whi_17_G (iv : Fin 3) : ℚ :=
  match iv.1 with
  | 0 => 5 / 2
  | 1 => 9 / 2
  | _ => 17 / 2

private def capsOf_17_G (iv : Fin 3) : List ℚ :=
  match iv.1 with
  | 0 => caps_17_w5_2
  | 1 => caps_17_w9_2
  | _ => caps_17_w17_2

private def chainOf_17_G (iv : Fin 3) (c : Fin 7) : WIntervalChainRat :=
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
  | _, 0 => chain_17_G_i2_r5
  | _, 1 => chain_17_G_i2_r6
  | _, 2 => chain_17_G_i2_r7
  | _, 3 => chain_17_G_i2_r8
  | _, 4 => chain_17_G_i2_r9
  | _, 5 => chain_17_G_i2_r10
  | _, _ => chain_17_G_i2_r11

private def ivList_17_G : List (Fin 3) := List.finRange 3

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
    535 8 61 1000 modulus_seventeen_W_G primes_seventeen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_seventeen_W_G.toFinset, q) = NQ_seventeen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_seventeen_W_G_eq.symm)
  have hlog_ge : (B_tgt_seventeen_W_G : ℝ) ≤ Real.log ((12252240 * NQ_seventeen_W_G : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 17 → ℕ, IsCounterexample v → IsPrimitive v →
      12252240 * NQ_seventeen_W_G ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_17_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 17) (M := 128)
    (by omega) hprev
    (D := 12252240) (N_Q := NQ_seventeen_W_G) (Q := primes_seventeen_W_G.toFinset) (facs := facsBase17)
    (tab := GcdShiftGen.dmaxTable 17) (Mn := StagedCells.sharpM_17)
    (B_tgt := B_tgt_seventeen_W_G) (B_prior := (some B_mid2_seventeen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_17_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_seventeen_W_G_m2 hprev hgenum hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_17_ok sharpM_17_bound_staged
    ivList_17_G Wlo_17_G Whi_17_G capsOf_17_G (fun _ => Fin 7) chainOf_17_G
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (5 / 2 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_17_G], by norm_num [Wlo_17_G]; linarith, by norm_num [Whi_17_G]; linarith⟩
    · push Not at h0
      by_cases h1 : w ≤ (9 / 2 : ℝ)
      · exact ⟨⟨1, by omega⟩, by simp [ivList_17_G], by norm_num [Wlo_17_G]; linarith, by norm_num [Whi_17_G]; linarith⟩
      · push Not at h1
        exact ⟨⟨2, by omega⟩, by simp [ivList_17_G], by norm_num [Wlo_17_G]; linarith, by norm_num [Whi_17_G]; linarith⟩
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
        exact MultiRankShapeCert.schurW (by omega) (54977 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r5_w5_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨1, hiv⟩ ⟨1, hck⟩ = chain_17_G_i1_r6 from rfl]; dsimp only [chain_17_G_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (17731 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r6_w5_2 u' hu0 hu hW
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
        exact MultiRankShapeCert.schurW (by omega) (6139 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w5_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨1, hiv⟩ ⟨6, hck⟩ = chain_17_G_i1_r11 from rfl]; dsimp only [chain_17_G_i1_r11]
        exact MultiRankShapeCert.schurW (by omega) (3959 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w5_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_17_G ⟨2, hiv⟩ ⟨0, hck⟩ = chain_17_G_i2_r5 from rfl]; dsimp only [chain_17_G_i2_r5]
        exact MultiRankShapeCert.directW (by omega) (46837 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r5_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨2, hiv⟩ ⟨1, hck⟩ = chain_17_G_i2_r6 from rfl]; dsimp only [chain_17_G_i2_r6]
        exact MultiRankShapeCert.directW (by omega) (23441 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r6_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨2, hiv⟩ ⟨2, hck⟩ = chain_17_G_i2_r7 from rfl]; dsimp only [chain_17_G_i2_r7]
        exact MultiRankShapeCert.directW (by omega) (29331 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r7_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨2, hiv⟩ ⟨3, hck⟩ = chain_17_G_i2_r8 from rfl]; dsimp only [chain_17_G_i2_r8]
        exact MultiRankShapeCert.directW (by omega) (29359 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_17_r8_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨2, hiv⟩ ⟨4, hck⟩ = chain_17_G_i2_r9 from rfl]; dsimp only [chain_17_G_i2_r9]
        exact MultiRankShapeCert.schurW (by omega) (18459 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r9_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨2, hiv⟩ ⟨5, hck⟩ = chain_17_G_i2_r10 from rfl]; dsimp only [chain_17_G_i2_r10]
        exact MultiRankShapeCert.schurW (by omega) (5953 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r10_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_17_G ⟨2, hiv⟩ ⟨6, hck⟩ = chain_17_G_i2_r11 from rfl]; dsimp only [chain_17_G_i2_r11]
        exact MultiRankShapeCert.schurW (by omega) (384 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_17_r11_w9_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_17_w5_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G, caps_17_w5_2] using hRle) (by simpa [capsOf_17_G, caps_17_w5_2] using hcap_ne) s hs
      simpa [Whi_17_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_17_w9_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_17_G, caps_17_w9_2] using hRle) (by simpa [capsOf_17_G, caps_17_w9_2] using hcap_ne) s hs
      simpa [Whi_17_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_17_w17_2_ok j hj1 hjle R hR0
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

end LonelyRunner.EighteenWCerts.TrackG
