module

public import LonelyRunner.Sieve.FlagDispatch
public import LonelyRunner.Sieve.StagedCells
public import LonelyRunner.Sieve.SchurShapeWCerts18
public import LonelyRunner.Sieve.RelationCaps
public import LonelyRunner.Sieve.GenumCaps
public import LonelyRunner.Sieve.RelationRankSchur
public import LonelyRunner.Sieve.ProductBoundExt

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 19` (`n = 18`) Certificates

Generated deterministically by `scripts/emit_multirank_w_certs.py`.
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 128,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 762.0000`
- **Track `G` (parameterized on `GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetI`):** `109` primes `[23..659]`, `ln(D · ∏ Q) = 619.1368 > B_tgt = 619.1100` across `3` `W`-intervals.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.NineteenWCerts.TrackGSetI

open scoped BigOperators Matrix
open LonelyRunner.FlagDispatch
open LonelyRunner.WeightedRounding
open LonelyRunner.SchurShapeW
open LonelyRunner.SchurShapeWCerts
open LonelyRunner.RppWSlice
open LonelyRunner.RelationCaps
open LonelyRunner.GenumCaps

/-! ## §1  Base Parameters (`D = 232792560`, `M_18`) and Profile Row Caps -/

def facsBase18 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]

theorem checkDvdFacs_18_ok : PddWaste.checkDvdFacs 232792560 facsBase18 = true := by
  decide +kernel

private theorem checkDvdFacs_one_ok : PddWaste.checkDvdFacs 1 [] = true := by
  decide +kernel

private theorem baseLcm_18_dvd_ce (v : Fin 18 → ℕ) (hv : IsCounterexample v) :
    232792560 ∣ speedProd v := by
  rw [← baseLcm_eighteen]
  exact WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv

private theorem sharpM_18_bound_staged : ∀ x : ℝ, 0 < x → x ≤ 1 →
    x ^ 2 / (Staged.speedWeight x) ^ 18 ≤ (StagedCells.sharpM_18 : ℝ) := by
  intro x hx0 hx1
  simpa [Staged.speedWeight, WeightedRounding.speedWeight] using StagedCells.sharpM_18_bound x hx0 hx1

private theorem scCap18_P_rowCap_4 : ∀ a, 5 ≤ a → a ≤ 18 → scCap18 4 a ≤ 253 := by
  decide +kernel
private theorem scCap18_P_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 18 → scCap18 5 a ≤ 4295 := by
  decide +kernel
private theorem scCap18_P_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 18 → scCap18 6 a ≤ 73005 := by
  decide +kernel
private theorem scCap18_P_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 18 → scCap18 7 a ≤ 1241081 := by
  decide +kernel
private theorem scCap18_P_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 18 → scCap18 8 a ≤ 27163265 := by
  decide +kernel
private theorem scCap18_P_rowCap_9 : ∀ a, 10 ≤ a → a ≤ 18 → scCap18 9 a ≤ 461775501 := by
  decide +kernel
private theorem scCap18_P_rowCap_10 : ∀ a, 11 ≤ a → a ≤ 18 → scCap18 10 a ≤ 16470692177 := by
  decide +kernel
private theorem scCap18_P_rowCap_11 : ∀ a, 12 ≤ a → a ≤ 18 → scCap18 11 a ≤ 34271896307633 := by
  decide +kernel

private theorem schurWJensen_18_r10_w1_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((381 / 20 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (1 / 2 : ℚ)) (H_val := (381 / 20 : ℚ))
    (u0Num := 0) (u0Den := 1) (s2_lo_num := 1) (s2_lo_den := 1) (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW

private theorem schurWJensen_18_r11_w1_2 :
    ∀ (u : Fin 18 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((25 / 2 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / 18) ≤
        (∑ i : Fin 18, u i ^ 2) * ∏ j : Fin 6, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 18) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (1 / 2 : ℚ)) (H_val := (25 / 2 : ℚ))
    (u0Num := 0) (u0Den := 1) (s2_lo_num := 1) (s2_lo_den := 1) (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_18_c1 (by decide +kernel) u hu0 hu hW


/-- Unconditional `H₀ = 1739` `r = 0` shape inequality for any `n = 18` counterexample,
reusing the exact Bernstein brackets of `ProductBoundExtHigh.lean` (`ellipsoid_speed_product_bound_eighteen`). -/
theorem h0_shape_eighteen_1739 (v : Fin 18 → ℕ) (hv : IsCounterexample v)
    (k₀ : Fin 18) (hmax : ∀ k, v k ≤ v k₀) :
    let u : Fin 18 → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    let q : Fin 18 → ℝ := fun i => Staged.speedWeight (u i)
    ((1739 : ℚ) : ℝ) * (∏ i : Fin 18, u i) ^ ((2 : ℝ) / (18 : ℝ)) ≤
      (∑ i : Fin 18, u i ^ 2 / q i) * (∏ i : Fin 18, q i) := by
  refine h0_shape_of_ellipsoid_certs (n := 18) (K := 10) (p₁ := 161) (p₂ := 4) (pm := 1)
    (Cm := 3561345109903368910473506112174) (Cp := 107011264384096327318489881511242064342466764335255251990498810068309815) (H₀ := 1739)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hv.1 hv.2 k₀ hmax
  · -- Middle factor: `A = 179`, `B = 18`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 179) (B := 18) (r₁l := (17 / 285)) (r₁h := (21 / 352))
      (r₂l := (197 / 222)) (r₂h := (134 / 151)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (17 / 285 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (17 / 285 : ℝ) ^ 2 := by norm_num
        suffices h : (17 / 285 : ℝ) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (17 / 285 : ℝ) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            -((18 : ℝ) * ((17 / 285 : ℝ) - x) ^2 +
              (4786 / 285 : ℝ) * ((17 / 285 : ℝ) - x) * x +
              (44 / 16245 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (18 : ℝ) * ((17 / 285 : ℝ) - x) ^2 +
              (4786 / 285 : ℝ) * ((17 / 285 : ℝ) - x) * x +
              (44 / 16245 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (21 / 352 : ℝ) := by linarith
        have hb : 0 ≤ (197 / 222 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((197 / 222 : ℝ) - (21 / 352 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((197 / 222 : ℝ) - (21 / 352 : ℝ)) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((197 / 222 : ℝ) - (21 / 352 : ℝ)) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            (3 / 30976 : ℝ) * ((197 / 222 : ℝ) - x) ^2 +
              (4550897 / 19536 : ℝ) * ((197 / 222 : ℝ) - x) * (x - (21 / 352 : ℝ)) +
              (44 / 12321 : ℝ) * (x - (21 / 352 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (134 / 151 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (134 / 151 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (134 / 151 : ℝ)) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (134 / 151 : ℝ)) ^ 2 *
            (-(2 * (179 : ℝ) - (18 : ℝ)) * x ^ 2 + 2 * ((179 : ℝ) - (18 : ℝ)) * x - (18 : ℝ)) =
            -((110 / 22801 : ℝ) * ((1 : ℝ) - x) ^2 +
              (4786 / 151 : ℝ) * ((1 : ℝ) - x) * (x - (134 / 151 : ℝ)) +
              (36 : ℝ) * (x - (134 / 151 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (110 / 22801 : ℝ) * ((1 : ℝ) - x) ^2 +
              (4786 / 151 : ℝ) * ((1 : ℝ) - x) * (x - (134 / 151 : ℝ)) +
              (36 : ℝ) * (x - (134 / 151 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 180`, `Ap = 176`, `Bp = 32`, `Cp = 340`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 18) (M := 180) (Ap := 176) (Bp := 32) (Cp := 340)
      (z₁l := (47 / 400)) (z₁h := (2 / 17)) (z₂l := (353 / 390)) (z₂h := (229 / 253))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (47 / 400 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (47 / 400 : ℝ) ^ 5 := by norm_num
        suffices h : (47 / 400 : ℝ) ^ 5 * pairDerivPoly 18 180 176 32 340 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (47 / 400 : ℝ) ^ 5 * pairDerivPoly 18 180 176 32 340 x =
            -((186624 : ℝ) * ((47 / 400 : ℝ) - x) ^5 +
              (17967744 / 25 : ℝ) * ((47 / 400 : ℝ) - x) ^4 * x +
              (10369274769 / 10000 : ℝ) * ((47 / 400 : ℝ) - x) ^3 * x ^2 +
              (5314340010417 / 8000000 : ℝ) * ((47 / 400 : ℝ) - x) ^2 * x ^3 +
              (127617079697117 / 800000000 : ℝ) * ((47 / 400 : ℝ) - x) * x ^4 +
              (18068594998559 / 256000000000 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (186624 : ℝ) * ((47 / 400 : ℝ) - x) ^5 +
              (17967744 / 25 : ℝ) * ((47 / 400 : ℝ) - x) ^4 * x +
              (10369274769 / 10000 : ℝ) * ((47 / 400 : ℝ) - x) ^3 * x ^2 +
              (5314340010417 / 8000000 : ℝ) * ((47 / 400 : ℝ) - x) ^2 * x ^3 +
              (127617079697117 / 800000000 : ℝ) * ((47 / 400 : ℝ) - x) * x ^4 +
              (18068594998559 / 256000000000 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (2 / 17 : ℝ) := by linarith
        have hb : 0 ≤ (353 / 390 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((353 / 390 : ℝ) - (2 / 17 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((353 / 390 : ℝ) - (2 / 17 : ℝ)) ^ 5 * pairDerivPoly 18 180 176 32 340 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((353 / 390 : ℝ) - (2 / 17 : ℝ)) ^ 5 * pairDerivPoly 18 180 176 32 340 x =
            (10739712 / 83521 : ℝ) * ((353 / 390 : ℝ) - x) ^5 +
              (17376708526096 / 16286595 : ℝ) * ((353 / 390 : ℝ) - x) ^4 * (x - (2 / 17 : ℝ)) +
              (571229157286952 / 186816825 : ℝ) * ((353 / 390 : ℝ) - x) ^3 * (x - (2 / 17 : ℝ)) ^2 +
              (231349111808151 / 79366625 : ℝ) * ((353 / 390 : ℝ) - x) ^2 * (x - (2 / 17 : ℝ)) ^3 +
              (22718587836557747 / 24580310625 : ℝ) * ((353 / 390 : ℝ) - x) * (x - (2 / 17 : ℝ)) ^4 +
              (160817480671 / 45112099500 : ℝ) * (x - (2 / 17 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (229 / 253 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (229 / 253 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (229 / 253 : ℝ)) ^ 5 * pairDerivPoly 18 180 176 32 340 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (229 / 253 : ℝ)) ^ 5 * pairDerivPoly 18 180 176 32 340 x =
            -((8634887903376 / 1036579476493 : ℝ) * ((1 : ℝ) - x) ^5 +
              (1803722007504 / 16194277 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (229 / 253 : ℝ)) +
              (7397319796896 / 16194277 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (229 / 253 : ℝ)) ^2 +
              (44928726048 / 64009 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (229 / 253 : ℝ)) ^3 +
              (121173456 / 253 : ℝ) * ((1 : ℝ) - x) * (x - (229 / 253 : ℝ)) ^4 +
              (122448 : ℝ) * (x - (229 / 253 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (8634887903376 / 1036579476493 : ℝ) * ((1 : ℝ) - x) ^5 +
              (1803722007504 / 16194277 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (229 / 253 : ℝ)) +
              (7397319796896 / 16194277 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (229 / 253 : ℝ)) ^2 +
              (44928726048 / 64009 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (229 / 253 : ℝ)) ^3 +
              (121173456 / 253 : ℝ) * ((1 : ℝ) - x) * (x - (229 / 253 : ℝ)) ^4 +
              (122448 : ℝ) * (x - (229 / 253 : ℝ)) ^5 by positivity])
      (pair_hbox_of_nat 18 180 176 32 340
        107011264384096327318489881511242064342466764335255251990498810068309815
        47 400 2 17 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide +kernel))
      (pair_hbox_of_nat 18 180 176 32 340
        107011264384096327318489881511242064342466764335255251990498810068309815
        353 390 229 253 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide +kernel))
      (pair_hat1_of_nat (n := 18) (by omega) (by decide +kernel))

/-! ## §2  Unconditional Prime-Free Multi-Rank Log Bound (`< 762.0000`) -/

def B_pf_eighteen_W : ℚ := 762

def caps_18_w9_1_pairs : List (ℕ × ℕ) :=
  [(7, 800), (69, 4000), (103, 4000), (137, 4000), (173, 4000), (21, 400), (1, 16), (293, 4000), (17, 200), (393, 4000), (113, 1000), (13, 100), (601, 4000), (701, 4000), (83, 400), (101, 400), (0, 1)]
def caps_18_w9_1 : List ℚ := ratCapsToList caps_18_w9_1_pairs
theorem caps_18_w9_1_ok : checkRatCapsNat 18 128 9 1 caps_18_w9_1_pairs = true := by
  decide +kernel

def chain_18_pf_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 6210 / 11,
  Dcell := 253,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133, 13 / 114],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000, 389029 / 20000000],
    B' := 77573 / 100,
    cert := { m := 1551, r := 23 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 15733000000000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 13 / 1000, 17 / 1000, 17 / 1000, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133, 13 / 114],
        ds := [183 / 1250000, 1953 / 10000000, 521 / 2000000, 1737 / 5000000, 579 / 1250000, 9469 / 10000000, 14099 / 10000000, 209 / 100000, 1557 / 500000, 23519 / 5000000, 36343 / 5000000, 58063 / 5000000, 97257 / 5000000],
        B' := 3045 / 4,
        cert := { m := 1522, r := 1 / 2, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1524, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1524, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1524, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1524, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1524, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1524, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1524, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1524, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1524, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1524, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_pf_i0_r4_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 1 []
      B_pf_eighteen_W none caps_18_w9_1 chain_18_pf_i0_r4 = true := by
  decide +kernel

def chain_18_pf_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 55663200 / 4627,
  Dcell := 4295,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 76781 / 100,
    cert := { m := 1535, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 5195100000000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 13 / 1000, 17 / 1000, 17 / 1000, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
        ds := [183 / 1250000, 1953 / 10000000, 521 / 2000000, 1737 / 5000000, 579 / 1250000, 9469 / 10000000, 14099 / 10000000, 209 / 100000, 1557 / 500000, 23519 / 5000000, 36343 / 5000000, 58063 / 5000000],
        B' := 18833 / 25,
        cert := { m := 1506, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1524, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1524, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1524, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1524, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1524, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1524, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1524, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1524, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1524, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1524, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_pf_i0_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 1 []
      B_pf_eighteen_W none caps_18_w9_1 chain_18_pf_i0_r5 = true := by
  decide +kernel

def chain_18_pf_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 946144800 / 3671,
  Dcell := 73005,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000],
    B' := 75529 / 100,
    cert := { m := 1510, r := 29 / 50, t := 4 }
  },
  steps := []
}

theorem chain_18_pf_i0_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 1 []
      B_pf_eighteen_W none caps_18_w9_1 chain_18_pf_i0_r6 = true := by
  decide +kernel

def chain_18_pf_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 804220488 / 145,
  Dcell := 1241081,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000],
    B' := 73859 / 100,
    cert := { m := 1477, r := 9 / 50, t := 4 }
  },
  steps := []
}

theorem chain_18_pf_i0_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 1 []
      B_pf_eighteen_W none caps_18_w9_1 chain_18_pf_i0_r7 = true := by
  decide +kernel

def chain_18_pf_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 352035914400 / 2281,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000],
    B' := 72029 / 100,
    cert := { m := 1440, r := 29 / 50, t := 4 }
  },
  steps := []
}

theorem chain_18_pf_i0_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 1 []
      B_pf_eighteen_W none caps_18_w9_1 chain_18_pf_i0_r8 = true := by
  decide +kernel

def chain_18_pf_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 9974350821600 / 2977,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000],
    B' := 17401 / 25,
    cert := { m := 1392, r := 2 / 25, t := 2 }
  },
  steps := []
}

theorem chain_18_pf_i0_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 1 []
      B_pf_eighteen_W none caps_18_w9_1 chain_18_pf_i0_r9 = true := by
  decide +kernel

def chain_18_pf_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 142306780409280 / 127,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000],
    B' := 34641 / 50,
    cert := { m := 1385, r := 16 / 25, t := 4 }
  },
  steps := []
}

theorem chain_18_pf_i0_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 1 []
      B_pf_eighteen_W none caps_18_w9_1 chain_18_pf_i0_r10 = true := by
  decide +kernel

def chain_18_pf_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 88832755229384736 / 25,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000],
    B' := 7063 / 10,
    cert := { m := 1412, r := 3 / 5, t := 4 }
  },
  steps := []
}

theorem chain_18_pf_i0_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 1 []
      B_pf_eighteen_W none caps_18_w9_1 chain_18_pf_i0_r11 = true := by
  decide +kernel

private def Wlo_18_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_18_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 9

private def capsOf_18_pf (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_18_w9_1

private def chainOf_18_pf (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_18_pf_i0_r4
  | _, 1 => chain_18_pf_i0_r5
  | _, 2 => chain_18_pf_i0_r6
  | _, 3 => chain_18_pf_i0_r7
  | _, 4 => chain_18_pf_i0_r8
  | _, 5 => chain_18_pf_i0_r9
  | _, 6 => chain_18_pf_i0_r10
  | _, _ => chain_18_pf_i0_r11

private def ivList_18_pf : List (Fin 1) := List.finRange 1

/-- **Unconditional Prime-Free Multi-Rank `W`-Sliced Log Bound for `n = 18` (`k = 19`):**
Proves `Real.log (speedProd v : ℝ) < 762.0000` with ZERO `GenumCaps` and ZERO `hcell`/`hcoloop`. -/
theorem log_speedProd_lt_eighteen_multirank_W
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 18 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_pf_eighteen_W : ℝ) := by
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 18) (M := 128)
    (by omega) hprev v hv hprim
    (D := 1) (N_Q := 1) (Q := ∅) (facs := [])
    (tab := GcdShiftGen.dmaxTable 18) (Mn := StagedCells.sharpM_18)
    (B_mid := B_pf_eighteen_W) (B_prior := none)
    (by omega) (by intro q hq; simp at hq) (by simp)
    checkDvdFacs_one_ok (by simp) GcdShiftGen.checkDmaxTable_18_ok sharpM_18_bound_staged
    (fun _ h => by cases h)
    ivList_18_pf Wlo_18_pf Whi_18_pf capsOf_18_pf (fun _ => Fin 8) chainOf_18_pf
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_18_pf], by norm_num [Wlo_18_pf]; linarith, by norm_num [Whi_18_pf]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 18 := by
      have h := LonelyRunner.rieszDelta_eighteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 18) (r_hi := 11) (by omega) hδ
      scCap18 34271896307633 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap18 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap18 r a ≤ (chainOf_18_pf iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap18 4 a ≤ 253 := scCap18_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap18 5 a ≤ 4295 := scCap18_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap18 6 a ≤ 73005 := scCap18_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap18 7 a ≤ 1241081 := scCap18_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap18 8 a ≤ 27163265 := scCap18_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap18 9 a ≤ 461775501 := scCap18_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap18 10 a ≤ 16470692177 := scCap18_P_rowCap_10 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap18 11 a ≤ 34271896307633 := scCap18_P_rowCap_11 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_18_pf iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 18) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_18_pf iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_18_pf iv ⟨7, by omega⟩).Dcell = 34271896307633 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨7, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_18_pf ⟨0, hiv⟩ ⟨0, hck⟩ = chain_18_pf_i0_r4 from rfl]; dsimp only [chain_18_pf_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2904 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_pf ⟨0, hiv⟩ ⟨1, hck⟩ = chain_18_pf_i0_r5 from rfl]; dsimp only [chain_18_pf_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (4627 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_pf ⟨0, hiv⟩ ⟨2, hck⟩ = chain_18_pf_i0_r6 from rfl]; dsimp only [chain_18_pf_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (3671 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_pf ⟨0, hiv⟩ ⟨3, hck⟩ = chain_18_pf_i0_r7 from rfl]; dsimp only [chain_18_pf_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (290) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_pf ⟨0, hiv⟩ ⟨4, hck⟩ = chain_18_pf_i0_r8 from rfl]; dsimp only [chain_18_pf_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_pf ⟨0, hiv⟩ ⟨5, hck⟩ = chain_18_pf_i0_r9 from rfl]; dsimp only [chain_18_pf_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_pf ⟨0, hiv⟩ ⟨6, hck⟩ = chain_18_pf_i0_r10 from rfl]; dsimp only [chain_18_pf_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (381 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_18_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_pf ⟨0, hiv⟩ ⟨7, hck⟩ = chain_18_pf_i0_r11 from rfl]; dsimp only [chain_18_pf_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (25 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_18_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_18_w9_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_pf, caps_18_w9_1] using hRle) (by simpa [capsOf_18_pf, caps_18_w9_1] using hcap_ne) s hs
      simpa [Whi_18_pf] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_18_pf_i0_r4_ok
      · exact chain_18_pf_i0_r5_ok
      · exact chain_18_pf_i0_r6_ok
      · exact chain_18_pf_i0_r7_ok
      · exact chain_18_pf_i0_r8_ok
      · exact chain_18_pf_i0_r9_ok
      · exact chain_18_pf_i0_r10_ok
      · exact chain_18_pf_i0_r11_ok

/-! ## §4  Track `G` (`GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetI`, `109` primes, `B_tgt = 619.1100`) -/

/-- Combined Track `G` relation-rank partition for `n = 18` (`k = 19`):
merges `GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetI` (for cells present in `GenumCaps.genumCaps18_SetI`,
automatically eliminating `maxg = 0` cells) with `RelationCaps*.rankR_det_le_scCap18` (for all other cells),
plus sharp odd-weight Hadamard overflow `≤ (17) ^ 11` for `R > 11`. -/
private def effCapG_18 (r a : ℕ) : ℕ :=
  match GenumCaps.cellMaxg? GenumCaps.genumCaps18_SetI r a with
  | some m => min (scCap18 r a) m
  | none => scCap18 r a

private theorem exists_dual_basis_genum_18
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetI)
    {v : Fin 18 → ℕ} (hv : IsCounterexample v) :
    (∃ (r a : ℕ) (h : Fin r → Fin 18 → ℤ),
      4 ≤ r ∧ r ≤ 11 ∧ r + 1 ≤ a ∧ a ≤ 18 ∧ 0 < effCapG_18 r a ∧
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r, ∑ s : Fin 18, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (effCapG_18 r a : ℝ)) ∨
    (∃ (h : Fin 11 → Fin 18 → ℤ),
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin 11, ∑ s : Fin 18, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ ((34271896307633 : ℕ) : ℝ)) := by
  classical
  have hv_inj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hδ_lo : (14 : ℝ) / 3 ≤ rieszDelta 18 := by
    have h := LonelyRunner.rieszDelta_eighteen_ge; push_cast at h; linarith
  have hδ_pos : 0 < rieszDelta 18 := by linarith
  obtain ⟨R, h_raw, _, hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ := exists_greedy_odd_basis v
  have hriesz_orig := riesz_odd_sub_even_gt_delta (by omega : 2 ≤ 18) hv.1 hv.2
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
        (rieszDelta 18 + (l1Weight h : ℝ)) / (2 : ℝ) ^ l1Weight h :=
      Finset.sum_nonneg fun h _ => div_nonneg (by positivity) (by positivity)
    linarith
  let U : Submodule ℚ (Fin 18 → ℚ) := Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k))
  let S : Finset (Fin 18) := Finset.univ.filter fun s : Fin 18 => ∃ k : Fin R, h_raw k s ≠ 0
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
      let emb : Fin S.card ↪o Fin 18 := S.orderEmbOfFin rfl
      let v_sub : Fin S.card → ℕ := fun i => v (emb i)
      let h_sub : Fin R → Fin S.card → ℤ := fun k i => h_raw k (emb i)
      have hraw_zero_out : ∀ (k : Fin R) (s : Fin 18), s ∉ S → h_raw k s = 0 := by
        intro k s hs; by_contra hne; exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨k, hne⟩⟩)
      have hspan_zero_out : ∀ {x : Fin 18 → ℤ}, vecQ x ∈ U → ∀ s ∉ S, x s = 0 := by
        intro x hx s hs
        have hq : vecQ x s = 0 := by
          refine Submodule.span_induction (p := fun y _ => y s = 0) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨k, rfl⟩; simp [vecQ, hraw_zero_out k s hs]
          · simp
          · intro y₁ y₂ _ _ h1 h2; simp [h1, h2]
          · intro c y _ hy; simp [hy]
        exact Int.cast_eq_zero.mp hq
      have hO_zero_out : ∀ {x : Fin 18 → ℤ},
          x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) → ∀ s ∉ S, x s = 0 :=
        fun hx => hspan_zero_out (hh_span _ hx)
      have hext_restrict : ∀ {x : Fin 18 → ℤ}, (∀ s ∉ S, x s = 0) →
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
      have ha_le : S.card ≤ 18 := (Finset.card_le_univ S).trans (by simp)
      -- First obtain `scCap` bound via support restriction
      have hodd_sum_eq :
          ∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 18 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
          ∑ y ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 18 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y := by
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
            (rieszDelta 18 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y ≤
          ∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
            (rieszDelta 18 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
        let imgE := ((ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))).image (extendFromSupport S rfl)
        have hsubE : imgE ⊆ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨hext_mem_ter.mp hy.1, ?_, by rw [extendFromSupport_l1Weight]; exact hy.2.2⟩
          intro h0; apply hy.2.1; rw [← hrestrict_ext y, h0]; rfl
        have hEq_img :
            ∑ y ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 18 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y =
            ∑ x ∈ imgE, (rieszDelta 18 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
          rw [Finset.sum_image (fun y₁ _ y₂ _ h => by rw [← hrestrict_ext y₁, ← hrestrict_ext y₂, h])]
          exact Finset.sum_congr rfl fun y _ => by rw [extendFromSupport_l1Weight]
        rw [hEq_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubE fun x _ _ => div_nonneg (by positivity) (by positivity)
      have hriesz_sub :
          rieszDelta 18 <
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
              (rieszDelta 18 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 18 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by linarith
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
      obtain ⟨b_sc, hb_sc_li, hb_sc_v, _, hb_sc_det⟩ := rankR_det_le_scCap18 (by omega) (by omega) hRa ha_le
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
      have hsc_pos : 0 < scCap18 R S.card := by
        have hposR : (0 : ℝ) < (scCap18 R S.card : ℝ) :=
          lt_of_lt_of_le (gramMat_det_pos_of_linearIndependent hb_sc_li) hb_sc_det
        exact_mod_cast hposR
      -- Now combine with `GenumCaps.cellMaxg? GenumCaps.genumCaps18_SetI R S.card`!
      cases hopt : GenumCaps.cellMaxg? GenumCaps.genumCaps18_SetI R S.card with
      | none =>
        refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
          by omega, hle, hRa, ha_le, by simpa [effCapG_18, hopt] using hsc_pos,
          hext_sc.1, hext_sc.2.1, ?_⟩
        simpa [effCapG_18, hopt] using hext_sc.2.2.2.1.trans_le hb_sc_det
      | some m_g =>
        have hmem := GenumCaps.mem_of_cellMaxg?_eq_some hopt
        have hsupp_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k)))).card = S.card :=
          congrArg Finset.card hS_eq_supp
        obtain ⟨hm_ne0, b_g, hb_g_li, hb_g_v, _, hb_g_det⟩ :=
          hgenum v hv.1 hv_inj hv.2 ⟨R, S.card, m_g⟩ hmem h_raw
            ⟨hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ hsupp_card
        have hm_pos : 0 < m_g := Nat.pos_of_ne_zero hm_ne0
        have heff_pos : 0 < effCapG_18 R S.card := by
          simp only [effCapG_18, hopt]; exact lt_min hsc_pos hm_pos
        by_cases hcmp : scCap18 R S.card ≤ m_g
        · refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
            by omega, hle, hRa, ha_le, heff_pos, hext_sc.1, hext_sc.2.1, ?_⟩
          have hmin : effCapG_18 R S.card = scCap18 R S.card := by
            simp [effCapG_18, hopt, Nat.min_eq_left hcmp]
          rw [hmin]; exact hext_sc.2.2.2.1.trans_le hb_sc_det
        · refine ⟨R, S.card, b_g, by omega, hle, hRa, ha_le, heff_pos, hb_g_li, hb_g_v, ?_⟩
          have hmin : effCapG_18 R S.card = m_g := by
            simp [effCapG_18, hopt, Nat.min_eq_right (Nat.le_of_not_ge hcmp)]
          rw [hmin, ← gramMat_eq_mul_transpose (fun k s => (b_g k s : ℝ))]
          exact hb_g_det
    · right
      let b_tr : Fin 11 → Fin 18 → ℤ := fun k => h_raw ⟨k.1, by omega⟩
      have hb_liQ : LinearIndependent ℚ (fun k : Fin 11 => vecQ (b_tr k)) :=
        hh_li.comp (fun k : Fin 11 => (⟨k.1, by omega⟩ : Fin R))
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      have hb_liR : LinearIndependent ℝ (fun k : Fin 11 => vecR (b_tr k)) :=
        linearIndependent_real_of_rat hb_liQ
      have hb_v : ∀ k : Fin 11, ∑ s : Fin 18, b_tr k s * (v s : ℤ) = 0 :=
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
          have hle_n : l1Weight (b_tr k) ≤ 18 := by
            unfold l1Weight
            calc ∑ s : Fin 18, (b_tr k s).natAbs
                ≤ ∑ _s : Fin 18, 1 := Finset.sum_le_sum fun s _ => by
                    rcases htern s with hs | hs | hs <;> simp [b_tr, hs]
              _ = 18 := by simp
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


private theorem effCapG_18_zero_4 : ∀ a, 5 ≤ a → a ≤ 18 → effCapG_18 4 a = 0 := by
  decide +kernel
private theorem effCapG_18_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 18 → effCapG_18 5 a ≤ 1199 := by
  decide +kernel
private theorem effCapG_18_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 18 → effCapG_18 6 a ≤ 73005 := by
  decide +kernel
private theorem effCapG_18_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 18 → effCapG_18 7 a ≤ 1241081 := by
  decide +kernel
private theorem effCapG_18_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 18 → effCapG_18 8 a ≤ 27163265 := by
  decide +kernel
private theorem effCapG_18_rowCap_9 : ∀ a, 10 ≤ a → a ≤ 18 → effCapG_18 9 a ≤ 461775501 := by
  decide +kernel
private theorem effCapG_18_rowCap_10 : ∀ a, 11 ≤ a → a ≤ 18 → effCapG_18 10 a ≤ 16470692177 := by
  decide +kernel
private theorem effCapG_18_rowCap_11 : ∀ a, 12 ≤ a → a ≤ 18 → effCapG_18 11 a ≤ 34271896307633 := by
  decide +kernel

def B_tgt_eighteen_W_G : ℚ := 61911 / 100
def primes_eighteen_W_G : List ℕ := [
  23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 163, 167, 173, 179,
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
  373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461,
  463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
  577, 587, 593, 599, 601, 607, 617, 619, 641, 643, 647, 653, 659
]
def NQ_eighteen_W_G : ℕ := 331701146817440757927402040384053883649817161931010899088652200762518916717810887631473067524701474991171362433230937338633192444723913471386908808622744382640468443959753109860688119090002955976670077099095271379311868495723471841992715573600319602310019997749
def modulus_eighteen_W_G : ℕ := 77217559122567886686260215130227286752783080657854570586749012765140730671165994127602951960128119598970758859519658974260007770179938310222645252045838739060494208668607463412430830604546658529376327523295761908284740905502816062185399759730286817039931468927183947440

theorem primes_eighteen_W_G_primeCert_ok :
    StagedCells.checkPrimeCert 232792560 B_tgt_eighteen_W_G primes_eighteen_W_G
      620 16 556 10000 modulus_eighteen_W_G = true := by
  decide +kernel

private theorem mod_eighteen_W_G_eq : 232792560 * NQ_eighteen_W_G = modulus_eighteen_W_G := by
  decide +kernel

def B_mid0_eighteen_W_G : ℚ := 763

def chain_18_G_m0_r0 : WIntervalChainRat := {
  r := 0,
  X := 1296 / 1739,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000, 389029 / 20000000, 3485031 / 100000000, 6894047 / 100000000, 7967039 / 50000000, 48533157 / 100000000],
    B' := 39669 / 50,
    cert := { m := 1586, r := 19 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 334680000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 21 / 2000, 17 / 1000, 17 / 1000, 19 / 1000, 27 / 1000, 33 / 1000, 41 / 1000, 9 / 190, 10 / 171, 11 / 152, 12 / 133, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [639 / 10000000, 133 / 625000, 1419 / 5000000, 473 / 1250000, 2523 / 5000000, 11617 / 10000000, 1549 / 1000000, 10327 / 5000000, 27539 / 10000000, 23519 / 5000000, 36343 / 5000000, 58063 / 5000000, 97257 / 5000000, 348503 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 3909 / 5,
        cert := { m := 1563, r := 3 / 5, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1526, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1526, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1526, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1526, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1526, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1526, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1526, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1526, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1526, r := 0, t := 1 }),
        ((5, 12), .pdd (10400000) { m := 1586, r := 0, t := 1 } 794 1 6 10),
        ((5, 13), .dmax { m := 1526, r := 0, t := 1 }),
        ((6, 11), .pdd (62100000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((6, 12), .pdd (22200000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((7, 10), .pdd (542000000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((7, 11), .pdd (154000000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((8, 9), .pdd (5540000000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((8, 10), .pdd (1150000000) { m := 1586, r := 0, t := 1 } 794 0 0 1)
      ]
    },
    {
      lamPrev := 92405000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 13 / 1000, 17 / 1000, 17 / 1000, 43 / 2000, 27 / 1000, 33 / 1000, 41 / 1000, 51 / 1000, 10 / 171, 11 / 152, 12 / 133, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [1209 / 10000000, 2517 / 10000000, 839 / 2500000, 179 / 400000, 6929 / 10000000, 2667 / 2500000, 7199 / 5000000, 907 / 400000, 15117 / 5000000, 40313 / 10000000, 36343 / 5000000, 58063 / 5000000, 97257 / 5000000, 348503 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 76981 / 100,
        cert := { m := 1539, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1526, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1526, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1526, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1526, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1526, r := 0, t := 1 }),
        ((5, 12), .pdd (4230000) { m := 1563, r := 0, t := 1 } 782 0 0 1),
        ((5, 13), .dmax { m := 1526, r := 0, t := 1 }),
        ((9, 8), .pdd (26500000000) { m := 1563, r := 0, t := 1 } 782 0 0 1),
        ((9, 9), .pdd (4000000000) { m := 1563, r := 0, t := 1 } 782 0 0 1)
      ]
    },
    {
      lamPrev := 24387000000000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 13 / 1000, 17 / 1000, 17 / 1000, 11 / 500, 13 / 400, 41 / 1000, 91 / 2000, 51 / 1000, 127 / 2000, 11 / 152, 12 / 133, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [1689 / 10000000, 3 / 12500, 1 / 3125, 4267 / 10000000, 7799 / 10000000, 6531 / 5000000, 17417 / 10000000, 23223 / 10000000, 6193 / 2000000, 22593 / 5000000, 60249 / 10000000, 58063 / 5000000, 97257 / 5000000, 348503 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 19093 / 25,
        cert := { m := 1527, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1526, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1526, r := 0, t := 1 }),
        ((5, 11), .pdd (4860000) { m := 1539, r := 3 / 5, t := 2 } 770 1 1 10),
        ((5, 12), .pdd (2000000) { m := 1539, r := 0, t := 1 } 770 0 0 1),
        ((5, 13), .dmax { m := 1526, r := 0, t := 1 }),
        ((6, 10), .pdd (26900000) { m := 1539, r := 3 / 5, t := 2 } 770 1 1 10),
        ((6, 11), .pdd (9090000) { m := 1539, r := 0, t := 1 } 770 0 0 1),
        ((6, 12), .pdd (3740000) { m := 1539, r := 0, t := 1 } 770 0 0 1),
        ((7, 9), .pdd (227000000) { m := 1539, r := 3 / 5, t := 2 } 770 1 19 100),
        ((7, 10), .pdd (58100000) { m := 1539, r := 0, t := 1 } 770 0 0 1),
        ((7, 11), .pdd (19600000) { m := 1539, r := 0, t := 1 } 770 0 0 1),
        ((8, 8), .pdd (3520000000) { m := 1539, r := 3 / 5, t := 4 } 770 1 19 100),
        ((8, 9), .pdd (610000000) { m := 1539, r := 0, t := 1 } 770 0 0 1),
        ((8, 10), .pdd (156000000) { m := 1539, r := 0, t := 1 } 770 0 0 1),
        ((10, 7), .pdd (146000000000) { m := 1539, r := 0, t := 1 } 770 0 0 1),
        ((10, 8), .pdd (14100000000) { m := 1539, r := 0, t := 1 } 770 0 0 1)
      ]
    },
    {
      lamPrev := 12394000000000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 13 / 1000, 17 / 1000, 17 / 1000, 1 / 40, 33 / 1000, 41 / 1000, 101 / 2000, 51 / 1000, 127 / 2000, 11 / 152, 12 / 133, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [1689 / 10000000, 3 / 12500, 1 / 3125, 4267 / 10000000, 9589 / 10000000, 6393 / 5000000, 17049 / 10000000, 5683 / 2500000, 3031 / 1000000, 22593 / 5000000, 60249 / 10000000, 58063 / 5000000, 97257 / 5000000, 348503 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 76263 / 100,
        cert := { m := 1525, r := 13 / 50, t := 4 }
      },
      closures := [
        ((5, 11), .pdd (2620000) { m := 1527, r := 11 / 25, t := 4 } 764 2 14 100),
        ((5, 12), .pdd (1120000) { m := 1527, r := 0, t := 1 } 764 0 0 1),
        ((5, 13), .dmax { m := 1526, r := 0, t := 1 }),
        ((6, 10), .pdd (16800000) { m := 1527, r := 0, t := 1 } 764 0 0 1),
        ((6, 11), .pdd (5930000) { m := 1527, r := 0, t := 1 } 764 0 0 1),
        ((6, 12), .pdd (2530000) { m := 1527, r := 0, t := 1 } 764 0 0 1),
        ((8, 8), .pdd (1490000000) { m := 1527, r := 0, t := 1 } 764 1 28 100),
        ((8, 9), .pdd (278000000) { m := 1527, r := 0, t := 1 } 764 0 0 1),
        ((8, 10), .pdd (75200000) { m := 1527, r := 0, t := 1 } 764 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m0_r0_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid0_eighteen_W_G none caps_18_w9_1 chain_18_G_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_eighteen_W_G_m0
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (_hgenum : GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetI)
    (hprime_divs : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_eighteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 18 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_eighteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_eighteen_W_G primes_eighteen_W_G
    620 16 556 10000 modulus_eighteen_W_G primes_eighteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_eighteen_W_G.toFinset, q) = NQ_eighteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_eighteen_W_G_eq.symm)
  have hdvd : 232792560 * NQ_eighteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_18_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 18) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_eighteen_W_G) (Q := primes_eighteen_W_G.toFinset) (facs := facsBase18)
    (tab := GcdShiftGen.dmaxTable 18) (Mn := StagedCells.sharpM_18)
    (B_mid := B_mid0_eighteen_W_G) (H0 := 1739) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_18_ok hdvd GcdShiftGen.checkDmaxTable_18_ok sharpM_18_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_18_w9_1 chain_18_G_m0_r0
    rfl (by norm_num [chain_18_G_m0_r0]) rfl (by norm_num [chain_18_G_m0_r0])
    (fun k₀ hmax => h0_shape_eighteen_1739 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_18_G_m0_r0, caps_18_w9_1] using rppAllOKWRat_of_checkRatCapsNat caps_18_w9_1_ok j hj1 hjle R hR0
        (by simpa [caps_18_w9_1] using hRle) (by simpa [caps_18_w9_1] using hcap_ne) s hs)
    chain_18_G_m0_r0_ok

def B_mid1_eighteen_W_G : ℚ := 679

def chain_18_G_m1_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 15539040 / 4627,
  Dcell := 1199,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 18908 / 25,
    cert := { m := 1512, r := 16 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1450300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 13 / 1000, 17 / 1000, 3 / 125, 33 / 1000, 41 / 1000, 99 / 2000, 51 / 1000, 127 / 2000, 11 / 152, 12 / 133],
        ds := [3419 / 100000000, 6739 / 50000000, 8459 / 20000000, 28197 / 50000000, 2997 / 3125000, 999 / 781250, 666 / 390625, 888 / 390625, 60621 / 20000000, 14121 / 3125000, 602497 / 100000000, 1161269 / 100000000],
        B' := 18503 / 25,
        cert := { m := 1480, r := 6 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 11), .pdd (1280000) { m := 1512, r := 0, t := 1 } 757 1 6 10),
        ((5, 12), .pdd (621000) { m := 1512, r := 0, t := 1 } 757 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 10), .pdd (7060000) { m := 1512, r := 0, t := 1 } 757 0 0 1),
        ((6, 11), .pdd (2710000) { m := 1512, r := 0, t := 1 } 757 0 0 1),
        ((6, 12), .pdd (1310000) { m := 1512, r := 0, t := 1 } 757 0 0 1),
        ((7, 9), .pdd (52300000) { m := 1512, r := 0, t := 1 } 757 0 0 1),
        ((7, 10), .pdd (15700000) { m := 1512, r := 0, t := 1 } 757 0 0 1),
        ((7, 11), .pdd (6030000) { m := 1512, r := 0, t := 1 } 757 0 0 1),
        ((8, 8), .pdd (524000000) { m := 1512, r := 0, t := 1 } 757 1 68 100),
        ((8, 9), .pdd (111000000) { m := 1512, r := 0, t := 1 } 757 0 0 1),
        ((8, 10), .pdd (33400000) { m := 1512, r := 0, t := 1 } 757 0 0 1),
        ((9, 8), .pdd (1640000000) { m := 1512, r := 0, t := 1 } 757 0 0 1),
        ((9, 9), .pdd (349000000) { m := 1512, r := 0, t := 1 } 757 0 0 1),
        ((10, 7), .pdd (21100000000) { m := 1512, r := 0, t := 1 } 757 0 0 1),
        ((10, 8), .pdd (2650000000) { m := 1512, r := 0, t := 1 } 757 0 0 1)
      ]
    },
    {
      lamPrev := 239500000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 1 / 125, 13 / 1000, 39 / 2000, 27 / 1000, 7 / 200, 21 / 500, 51 / 1000, 127 / 2000, 127 / 2000, 161 / 2000, 12 / 133],
        ds := [3419 / 100000000, 22177 / 100000000, 8399 / 20000000, 79341 / 100000000, 26447 / 25000000, 141051 / 100000000, 47017 / 25000000, 125379 / 50000000, 41793 / 12500000, 13931 / 3125000, 352113 / 50000000, 938969 / 100000000],
        B' := 18221 / 25,
        cert := { m := 1457, r := 17 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 12), .pdd (80300) { m := 1480, r := 0, t := 1 } 741 8 11 100),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 11), .pdd (365000) { m := 1480, r := 0, t := 1 } 741 0 0 1),
        ((5, 12), .pdd (194000) { m := 1480, r := 0, t := 1 } 741 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 9), .pdd (5570000) { m := 1480, r := 0, t := 1 } 741 4 22 100),
        ((6, 10), .pdd (1940000) { m := 1480, r := 0, t := 1 } 741 0 0 1),
        ((6, 11), .pdd (835000) { m := 1480, r := 0, t := 1 } 741 0 0 1),
        ((6, 12), .pdd (445000) { m := 1480, r := 0, t := 1 } 741 0 0 1),
        ((7, 8), .pdd (51600000) { m := 1480, r := 0, t := 1 } 741 2 44 100),
        ((7, 9), .pdd (13200000) { m := 1480, r := 0, t := 1 } 741 0 0 1),
        ((7, 10), .pdd (4600000) { m := 1480, r := 0, t := 1 } 741 0 0 1),
        ((7, 11), .pdd (1980000) { m := 1480, r := 0, t := 1 } 741 0 0 1),
        ((8, 8), .pdd (107000000) { m := 1480, r := 0, t := 1 } 741 0 0 1),
        ((8, 9), .pdd (27400000) { m := 1480, r := 0, t := 1 } 741 0 0 1),
        ((8, 10), .pdd (9550000) { m := 1480, r := 0, t := 1 } 741 0 0 1),
        ((9, 7), .pdd (1130000000) { m := 1480, r := 0, t := 1 } 741 0 0 1),
        ((9, 8), .pdd (183000000) { m := 1480, r := 0, t := 1 } 741 0 0 1),
        ((9, 9), .pdd (46900000) { m := 1480, r := 0, t := 1 } 741 0 0 1),
        ((11, 6), .pdd (62300000000) { m := 1480, r := 0, t := 1 } 741 4 22 100),
        ((11, 7), .pdd (4800000000) { m := 1480, r := 0, t := 1 } 741 0 0 1)
      ]
    },
    {
      lamPrev := 68431000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 19 / 2000, 13 / 1000, 43 / 2000, 63 / 2000, 41 / 1000, 51 / 1000, 7 / 125, 127 / 2000, 37 / 500, 161 / 2000, 12 / 133],
        ds := [3419 / 100000000, 13751 / 50000000, 3667 / 10000000, 21569 / 25000000, 23007 / 20000000, 7669 / 5000000, 204507 / 100000000, 68169 / 25000000, 22723 / 6250000, 242379 / 50000000, 80793 / 12500000, 26931 / 3125000],
        B' := 72439 / 100,
        cert := { m := 1448, r := 39 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 12), .pdd (36000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 10), .pdd (286000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((5, 11), .pdd (134000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((5, 12), .pdd (76100) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 9), .pdd (1600000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((6, 10), .pdd (615000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((6, 11), .pdd (288000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((6, 12), .pdd (164000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((7, 8), .pdd (11300000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((7, 9), .pdd (3290000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((7, 10), .pdd (1270000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((7, 11), .pdd (592000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((8, 7), .pdd (150000000) { m := 1457, r := 3 / 5, t := 2 } 729 1 1 10),
        ((8, 8), .pdd (28900000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((8, 9), .pdd (8440000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((8, 10), .pdd (3250000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((10, 6), .pdd (6390000000) { m := 1457, r := 17 / 25, t := 4 } 729 2 8 100),
        ((10, 7), .pdd (629000000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((10, 8), .pdd (121000000) { m := 1457, r := 0, t := 1 } 729 0 0 1)
      ]
    },
    {
      lamPrev := 41728000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 19 / 2000, 13 / 1000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 123 / 2000, 127 / 2000, 161 / 2000, 161 / 2000, 12 / 133],
        ds := [4899 / 100000000, 6717 / 25000000, 2239 / 6250000, 21569 / 25000000, 23007 / 20000000, 7669 / 5000000, 204507 / 100000000, 68169 / 25000000, 22723 / 6250000, 242379 / 50000000, 80793 / 12500000, 26931 / 3125000],
        B' := 72157 / 100,
        cert := { m := 1443, r := 7 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 10), .pdd (191000) { m := 1448, r := 0, t := 1 } 725 0 0 1),
        ((5, 11), .pdd (92300) { m := 1448, r := 0, t := 1 } 725 0 0 1),
        ((5, 12), .pdd (53900) { m := 1448, r := 0, t := 1 } 725 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((8, 7), .pdd (71400000) { m := 1448, r := 7 / 10, t := 2 } 725 4 15 100),
        ((8, 8), .pdd (14700000) { m := 1448, r := 0, t := 1 } 725 0 0 1),
        ((8, 9), .pdd (4520000) { m := 1448, r := 0, t := 1 } 725 0 0 1),
        ((8, 10), .pdd (1810000) { m := 1448, r := 0, t := 1 } 725 0 0 1),
        ((10, 6), .pdd (2670000000) { m := 1448, r := 7 / 10, t := 2 } 725 2 3 10),
        ((10, 7), .pdd (289000000) { m := 1448, r := 0, t := 1 } 725 0 0 1),
        ((10, 8), .pdd (59700000) { m := 1448, r := 0, t := 1 } 725 0 0 1)
      ]
    },
    {
      lamPrev := 30513000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 19 / 2000, 13 / 1000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 127 / 2000, 161 / 2000, 161 / 2000, 12 / 133],
        ds := [639 / 10000000, 1311 / 5000000, 437 / 1250000, 4313 / 5000000, 5751 / 5000000, 15337 / 10000000, 409 / 200000, 27267 / 10000000, 9089 / 2500000, 1939 / 400000, 32317 / 5000000, 86179 / 10000000],
        B' := 35981 / 50,
        cert := { m := 1439, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1358, r := 0, t := 1 }),
        ((8, 7), .pdd (48100000) { m := 1443, r := 0, t := 1 } 722 0 0 1),
        ((8, 8), .pdd (10300000) { m := 1443, r := 0, t := 1 } 722 0 0 1),
        ((8, 9), .pdd (3290000) { m := 1443, r := 0, t := 1 } 722 0 0 1),
        ((8, 10), .pdd (1350000) { m := 1443, r := 0, t := 1 } 722 0 0 1)
      ]
    },
    {
      lamPrev := 24576000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 19 / 2000, 27 / 2000, 9 / 400, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 127 / 2000, 161 / 2000, 161 / 2000, 37 / 400],
        ds := [639 / 10000000, 2849 / 10000000, 3799 / 10000000, 4531 / 5000000, 12083 / 10000000, 16111 / 10000000, 10741 / 5000000, 28643 / 10000000, 38191 / 10000000, 25461 / 5000000, 8487 / 1250000, 2829 / 312500],
        B' := 35707 / 50,
        cert := { m := 1428, r := 7 / 25, t := 4 }
      },
      closures := [
        ((3, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 11), .pdd (32600) { m := 1439, r := 0, t := 1 } 720 1 3 10),
        ((4, 12), .pdd (19600) { m := 1439, r := 0, t := 1 } 720 0 0 1),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((12, 5), .pdd (181000000000) { m := 1439, r := 1 / 5, t := 2 } 720 4 95 1000),
        ((12, 6), .pdd (7410000000) { m := 1439, r := 0, t := 1 } 720 0 0 1)
      ]
    },
    {
      lamPrev := 13362000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 19 / 2000, 31 / 2000, 13 / 500, 33 / 1000, 43 / 1000, 51 / 1000, 127 / 2000, 9 / 125, 161 / 2000, 161 / 2000, 207 / 2000],
        ds := [639 / 10000000, 2969 / 10000000, 5999 / 10000000, 4627 / 5000000, 12339 / 10000000, 4113 / 2500000, 21937 / 10000000, 117 / 40000, 39 / 10000, 52001 / 10000000, 13867 / 2000000, 169263 / 10000000],
        B' := 17563 / 25,
        cert := { m := 1405, r := 1 / 25, t := 2 }
      },
      closures := [
        ((3, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 11), .pdd (18600) { m := 1428, r := 0, t := 1 } 715 4 21 100),
        ((4, 12), .pdd (11600) { m := 1428, r := 0, t := 1 } 715 0 0 1),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 8), .pdd (1260000) { m := 1428, r := 0, t := 1 } 715 2 43 100),
        ((6, 9), .pdd (438000) { m := 1428, r := 0, t := 1 } 715 0 0 1),
        ((6, 10), .pdd (193000) { m := 1428, r := 0, t := 1 } 715 0 0 1),
        ((6, 11), .pdd (100000) { m := 1428, r := 0, t := 1 } 715 0 0 1),
        ((6, 12), .pdd (62100) { m := 1428, r := 0, t := 1 } 715 0 0 1),
        ((9, 6), .pdd (338000000) { m := 1428, r := 7 / 25, t := 4 } 715 64 134 10000),
        ((9, 7), .pdd (45700000) { m := 1428, r := 0, t := 1 } 715 0 0 1),
        ((9, 8), .pdd (11000000) { m := 1428, r := 0, t := 1 } 715 0 0 1),
        ((9, 9), .pdd (3820000) { m := 1428, r := 0, t := 1 } 715 0 0 1),
        ((12, 5), .pdd (46400000000) { m := 1428, r := 1 / 5, t := 2 } 715 8 107 1000),
        ((12, 6), .pdd (2270000000) { m := 1428, r := 0, t := 1 } 715 0 0 1)
      ]
    },
    {
      lamPrev := 3672100000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 3 / 250, 17 / 1000, 27 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 129 / 2000, 161 / 2000, 161 / 2000, 103 / 1000, 13 / 125],
        ds := [809 / 10000000, 2303 / 5000000, 3071 / 5000000, 11391 / 10000000, 15189 / 10000000, 20253 / 10000000, 5401 / 2000000, 36007 / 10000000, 4801 / 1000000, 32007 / 5000000, 85353 / 10000000, 28451 / 2500000],
        B' := 17121 / 25,
        cert := { m := 1369, r := 17 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 11), .pdd (8310) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((4, 12), .pdd (5520) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 9), .pdd (55200) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((5, 10), .pdd (27000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((5, 11), .pdd (15200) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((5, 12), .pdd (10100) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 8), .pdd (300000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((6, 9), .pdd (119000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((6, 10), .pdd (58200) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((6, 11), .pdd (32900) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((6, 12), .pdd (21900) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((7, 7), .pdd (2050000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((7, 8), .pdd (594000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((7, 9), .pdd (235000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((7, 10), .pdd (115000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((7, 11), .pdd (65000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((8, 6), .pdd (33600000) { m := 1405, r := 0, t := 1 } 703 1 48 100),
        ((8, 7), .pdd (5840000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((8, 8), .pdd (1690000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((8, 9), .pdd (670000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((8, 10), .pdd (327000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((9, 6), .pdd (52500000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((9, 7), .pdd (9140000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((9, 8), .pdd (2640000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((9, 9), .pdd (1050000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((11, 5), .pdd (2550000000) { m := 1405, r := 0, t := 1 } 703 2 24 100),
        ((11, 6), .pdd (182000000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((11, 7), .pdd (31600000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((12, 5), .pdd (6880000000) { m := 1405, r := 0, t := 1 } 703 0 0 1),
        ((12, 6), .pdd (491000000) { m := 1405, r := 0, t := 1 } 703 0 0 1)
      ]
    },
    {
      lamPrev := 515050000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 13 / 1000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 13 / 125, 223 / 2000],
        ds := [1689 / 10000000, 5069 / 10000000, 1951 / 2000000, 13007 / 10000000, 17343 / 10000000, 37 / 16000, 15417 / 5000000, 5139 / 1250000, 1713 / 312500, 73089 / 10000000, 24363 / 2500000, 129937 / 10000000],
        B' := 13249 / 20,
        cert := { m := 1324, r := 9 / 10, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 12), .pdd (677) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((3, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 10), .pdd (3090) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((4, 11), .pdd (1990) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((4, 12), .pdd (1470) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 8), .pdd (24500) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((5, 9), .pdd (11900) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((5, 10), .pdd (6850) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((5, 11), .pdd (4400) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((5, 12), .pdd (3250) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 7), .pdd (144000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((6, 8), .pdd (54700) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((6, 9), .pdd (26600) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((6, 10), .pdd (15300) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((6, 11), .pdd (9800) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((6, 12), .pdd (7240) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((8, 6), .pdd (2360000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((8, 7), .pdd (603000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((8, 8), .pdd (229000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((8, 9), .pdd (112000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((8, 10), .pdd (63900) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((9, 5), .pdd (35000000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((9, 6), .pdd (4440000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((9, 7), .pdd (1130000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((9, 8), .pdd (431000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((9, 9), .pdd (210000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((10, 5), .pdd (61400000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((10, 6), .pdd (7780000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((10, 7), .pdd (1990000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((10, 8), .pdd (755000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((11, 5), .pdd (139000000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((11, 6), .pdd (17600000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((11, 7), .pdd (4490000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((12, 4), .pdd (9430000000) { m := 1369, r := 3 / 5, t := 4 } 685 1 16 100),
        ((12, 5), .pdd (290000000) { m := 1369, r := 0, t := 1 } 685 0 0 1),
        ((12, 6), .pdd (36800000) { m := 1369, r := 0, t := 1 } 685 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m1_i0_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid1_eighteen_W_G (some B_mid0_eighteen_W_G) caps_18_w9_1 chain_18_G_m1_i0_r5 = true := by
  decide +kernel

def chain_18_G_m1_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 946144800 / 3671,
  Dcell := 73005,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000],
    B' := 75529 / 100,
    cert := { m := 1510, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 1025500000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 13 / 1000, 17 / 1000, 51 / 2000, 33 / 1000, 41 / 1000, 99 / 2000, 51 / 1000, 127 / 2000, 11 / 152],
        ds := [3419 / 100000000, 6739 / 50000000, 8459 / 20000000, 28197 / 50000000, 2997 / 3125000, 999 / 781250, 666 / 390625, 888 / 390625, 60621 / 20000000, 14121 / 3125000, 602497 / 100000000],
        B' := 18477 / 25,
        cert := { m := 1478, r := 4 / 25, t := 2 }
      },
      closures := [
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 11), .pdd (1140000) { m := 1510, r := 1 / 2, t := 2 } 756 2 35 100),
        ((5, 12), .pdd (553000) { m := 1510, r := 0, t := 1 } 756 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 10), .pdd (6490000) { m := 1510, r := 0, t := 1 } 756 0 0 1),
        ((6, 11), .pdd (2670000) { m := 1510, r := 0, t := 1 } 756 0 0 1),
        ((6, 12), .pdd (1300000) { m := 1510, r := 0, t := 1 } 756 0 0 1),
        ((7, 9), .pdd (45000000) { m := 1510, r := 0, t := 1 } 756 0 0 1),
        ((7, 10), .pdd (14400000) { m := 1510, r := 0, t := 1 } 756 0 0 1),
        ((7, 11), .pdd (5940000) { m := 1510, r := 0, t := 1 } 756 0 0 1),
        ((8, 8), .pdd (442000000) { m := 1510, r := 29 / 50, t := 4 } 756 16 443 10000),
        ((8, 9), .pdd (95700000) { m := 1510, r := 0, t := 1 } 756 0 0 1),
        ((8, 10), .pdd (30700000) { m := 1510, r := 0, t := 1 } 756 0 0 1),
        ((9, 8), .pdd (1390000000) { m := 1510, r := 0, t := 1 } 756 0 0 1),
        ((9, 9), .pdd (300000000) { m := 1510, r := 0, t := 1 } 756 0 0 1),
        ((10, 7), .pdd (17300000000) { m := 1510, r := 0, t := 1 } 756 0 0 1),
        ((10, 8), .pdd (2240000000) { m := 1510, r := 0, t := 1 } 756 0 0 1)
      ]
    },
    {
      lamPrev := 169350000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 13 / 1000, 41 / 2000, 27 / 1000, 69 / 2000, 83 / 2000, 51 / 1000, 127 / 2000, 127 / 2000, 2 / 25],
        ds := [3419 / 100000000, 13751 / 50000000, 3667 / 10000000, 79341 / 100000000, 26447 / 25000000, 141051 / 100000000, 47017 / 25000000, 125379 / 50000000, 41793 / 12500000, 13931 / 3125000, 189401 / 20000000],
        B' := 72251 / 100,
        cert := { m := 1445, r := 1 / 50, t := 2 }
      },
      closures := [
        ((2, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 12), .pdd (74100) { m := 1478, r := 0, t := 1 } 740 2 46 100),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 11), .pdd (359000) { m := 1478, r := 0, t := 1 } 740 0 0 1),
        ((5, 12), .pdd (192000) { m := 1478, r := 0, t := 1 } 740 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 9), .pdd (4930000) { m := 1478, r := 0, t := 1 } 740 2 46 100),
        ((6, 10), .pdd (1830000) { m := 1478, r := 0, t := 1 } 740 0 0 1),
        ((6, 11), .pdd (847000) { m := 1478, r := 0, t := 1 } 740 0 0 1),
        ((6, 12), .pdd (453000) { m := 1478, r := 0, t := 1 } 740 0 0 1),
        ((7, 8), .pdd (44800000) { m := 1478, r := 0, t := 1 } 740 2 46 100),
        ((7, 9), .pdd (11700000) { m := 1478, r := 0, t := 1 } 740 0 0 1),
        ((7, 10), .pdd (4350000) { m := 1478, r := 0, t := 1 } 740 0 0 1),
        ((7, 11), .pdd (2010000) { m := 1478, r := 0, t := 1 } 740 0 0 1),
        ((8, 8), .pdd (90200000) { m := 1478, r := 0, t := 1 } 740 0 0 1),
        ((8, 9), .pdd (23600000) { m := 1478, r := 0, t := 1 } 740 0 0 1),
        ((8, 10), .pdd (8760000) { m := 1478, r := 0, t := 1 } 740 0 0 1),
        ((9, 7), .pdd (929000000) { m := 1478, r := 0, t := 1 } 740 1 9 10),
        ((9, 8), .pdd (154000000) { m := 1478, r := 0, t := 1 } 740 0 0 1),
        ((9, 9), .pdd (40300000) { m := 1478, r := 0, t := 1 } 740 0 0 1),
        ((11, 6), .pdd (50400000000) { m := 1478, r := 0, t := 1 } 740 4 23 100),
        ((11, 7), .pdd (4030000000) { m := 1478, r := 0, t := 1 } 740 0 0 1)
      ]
    },
    {
      lamPrev := 26868000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 19 / 2000, 13 / 1000, 11 / 500, 33 / 1000, 41 / 1000, 51 / 1000, 31 / 500, 127 / 2000, 161 / 2000, 161 / 2000],
        ds := [639 / 10000000, 1311 / 5000000, 437 / 1250000, 117 / 125000, 39 / 31250, 26 / 15625, 22187 / 10000000, 29583 / 10000000, 7889 / 2000000, 26297 / 5000000, 35063 / 5000000],
        B' := 71003 / 100,
        cert := { m := 1420, r := 3 / 50, t := 2 }
      },
      closures := [
        ((1, 17), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 11), .pdd (42700) { m := 1445, r := 0, t := 1 } 723 2 24 100),
        ((4, 12), .pdd (25200) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 10), .pdd (165000) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((5, 11), .pdd (86100) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((5, 12), .pdd (50800) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 9), .pdd (893000) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((6, 10), .pdd (385000) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((6, 11), .pdd (201000) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((6, 12), .pdd (118000) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((7, 8), .pdd (5800000) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((7, 9), .pdd (1840000) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((7, 10), .pdd (793000) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((7, 11), .pdd (413000) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((8, 7), .pdd (52200000) { m := 1445, r := 0, t := 1 } 723 2 24 100),
        ((8, 8), .pdd (11200000) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((8, 9), .pdd (3550000) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((8, 10), .pdd (1530000) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((10, 6), .pdd (1890000000) { m := 1445, r := 0, t := 1 } 723 1 4 10),
        ((10, 7), .pdd (217000000) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((10, 8), .pdd (46500000) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((11, 6), .pdd (5710000000) { m := 1445, r := 0, t := 1 } 723 0 0 1),
        ((11, 7), .pdd (654000000) { m := 1445, r := 0, t := 1 } 723 0 0 1)
      ]
    },
    {
      lamPrev := 6715200000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 1 / 100, 17 / 1000, 27 / 1000, 69 / 2000, 23 / 500, 21 / 400, 127 / 2000, 19 / 250, 161 / 2000, 169 / 2000],
        ds := [639 / 10000000, 3359 / 10000000, 7559 / 10000000, 10161 / 10000000, 3387 / 2500000, 1129 / 625000, 12043 / 5000000, 6423 / 2000000, 2141 / 500000, 28547 / 5000000, 38063 / 5000000],
        B' := 13899 / 20,
        cert := { m := 1389, r := 9 / 10, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 11), .pdd (14300) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((4, 12), .pdd (9050) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 9), .pdd (128500) { m := 1420, r := 0, t := 1 } 711 16 6 100),
        ((5, 10), .pdd (62000) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((5, 11), .pdd (35400) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((5, 12), .pdd (22500) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 8), .pdd (695000) { m := 1420, r := 0, t := 1 } 711 8 12 100),
        ((6, 9), .pdd (254000) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((6, 10), .pdd (123000) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((6, 11), .pdd (70100) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((6, 12), .pdd (44500) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((7, 7), .pdd (6520000) { m := 1420, r := 0, t := 1 } 711 8 12 100),
        ((7, 8), .pdd (1700000) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((7, 9), .pdd (621000) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((7, 10), .pdd (300000) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((7, 11), .pdd (171000) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((8, 7), .pdd (12600000) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((8, 8), .pdd (3290000) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((8, 9), .pdd (1200000) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((8, 10), .pdd (582000) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((9, 6), .pdd (151000000) { m := 1420, r := 0, t := 1 } 711 8 12 100),
        ((9, 7), .pdd (22700000) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((9, 8), .pdd (5900000) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((9, 9), .pdd (2160000) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((11, 5), .pdd (16400000000) { m := 1420, r := 3 / 50, t := 2 } 711 64 151 10000),
        ((11, 6), .pdd (935000000) { m := 1420, r := 0, t := 1 } 711 0 0 1),
        ((11, 7), .pdd (140000000) { m := 1420, r := 0, t := 1 } 711 0 0 1)
      ]
    },
    {
      lamPrev := 1257000000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 13 / 1000, 21 / 1000, 13 / 400, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000, 161 / 2000, 9 / 100, 13 / 125],
        ds := [1689 / 10000000, 5069 / 10000000, 5439 / 5000000, 15387 / 10000000, 5129 / 2500000, 5471 / 2000000, 18237 / 5000000, 48633 / 10000000, 12969 / 2000000, 4323 / 500000, 1441 / 125000],
        B' := 32467 / 50,
        cert := { m := 1298, r := 17 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 12), .pdd (1330) { m := 1389, r := 9 / 10, t := 2 } 695 0 0 1),
        ((3, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 10), .pdd (6490) { m := 1389, r := 9 / 10, t := 4 } 695 1 5 100),
        ((4, 11), .pdd (4130) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((4, 12), .pdd (2860) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 9), .pdd (27900) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((5, 10), .pdd (15400) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((5, 11), .pdd (9820) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((5, 12), .pdd (6810) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 8), .pdd (138000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((6, 9), .pdd (60200) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((6, 10), .pdd (33300) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((6, 11), .pdd (21200) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((6, 12), .pdd (14700) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((7, 7), .pdd (830000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((7, 8), .pdd (273000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((7, 9), .pdd (119000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((7, 10), .pdd (65900) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((7, 11), .pdd (41900) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((8, 6), .pdd (7950000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((8, 7), .pdd (1650000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((8, 8), .pdd (543000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((8, 9), .pdd (237000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((8, 10), .pdd (131000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((9, 6), .pdd (17700000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((9, 7), .pdd (3690000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((9, 8), .pdd (1210000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((9, 9), .pdd (529000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((10, 5), .pdd (382000000) { m := 1389, r := 9 / 10, t := 2 } 695 0 0 1),
        ((10, 6), .pdd (35600000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((10, 7), .pdd (7410000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((10, 8), .pdd (2430000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((11, 5), .pdd (636000000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((11, 6), .pdd (59200000) { m := 1389, r := 0, t := 1 } 695 0 0 1),
        ((11, 7), .pdd (12300000) { m := 1389, r := 0, t := 1 } 695 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m1_i0_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid1_eighteen_W_G (some B_mid0_eighteen_W_G) caps_18_w9_1 chain_18_G_m1_i0_r6 = true := by
  decide +kernel

def chain_18_G_m1_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 804220488 / 145,
  Dcell := 1241081,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000],
    B' := 73859 / 100,
    cert := { m := 1477, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 126710000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 19 / 2000, 13 / 1000, 43 / 2000, 27 / 1000, 9 / 250, 21 / 500, 51 / 1000, 127 / 2000, 127 / 2000],
        ds := [3419 / 100000000, 13751 / 50000000, 3667 / 10000000, 79341 / 100000000, 26447 / 25000000, 141051 / 100000000, 47017 / 25000000, 125379 / 50000000, 41793 / 12500000, 13931 / 3125000],
        B' := 70819 / 100,
        cert := { m := 1416, r := 19 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 12), .pdd (70900) { m := 1477, r := 0, t := 1 } 739 1 4 10),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 11), .pdd (368000) { m := 1477, r := 0, t := 1 } 739 0 0 1),
        ((5, 12), .pdd (196000) { m := 1477, r := 0, t := 1 } 739 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 9), .pdd (4560000) { m := 1477, r := 1 / 10, t := 2 } 739 4 1 10),
        ((6, 10), .pdd (1720000) { m := 1477, r := 0, t := 1 } 739 0 0 1),
        ((6, 11), .pdd (794000) { m := 1477, r := 0, t := 1 } 739 0 0 1),
        ((6, 12), .pdd (424000) { m := 1477, r := 0, t := 1 } 739 0 0 1),
        ((7, 8), .pdd (40600000) { m := 1477, r := 9 / 50, t := 2 } 739 32 128 10000),
        ((7, 9), .pdd (11500000) { m := 1477, r := 0, t := 1 } 739 0 0 1),
        ((7, 10), .pdd (4340000) { m := 1477, r := 0, t := 1 } 739 0 0 1),
        ((7, 11), .pdd (2000000) { m := 1477, r := 0, t := 1 } 739 0 0 1),
        ((8, 8), .pdd (84200000) { m := 1477, r := 0, t := 1 } 739 0 0 1),
        ((8, 9), .pdd (23800000) { m := 1477, r := 0, t := 1 } 739 0 0 1),
        ((8, 10), .pdd (9000000) { m := 1477, r := 0, t := 1 } 739 0 0 1),
        ((9, 7), .pdd (810000000) { m := 1477, r := 0, t := 1 } 739 0 0 1),
        ((9, 8), .pdd (144000000) { m := 1477, r := 0, t := 1 } 739 0 0 1),
        ((9, 9), .pdd (40800000) { m := 1477, r := 0, t := 1 } 739 0 0 1),
        ((10, 7), .pdd (2610000000) { m := 1477, r := 0, t := 1 } 739 0 0 1),
        ((10, 8), .pdd (464000000) { m := 1477, r := 0, t := 1 } 739 0 0 1)
      ]
    },
    {
      lamPrev := 4325400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 11 / 1000, 17 / 1000, 27 / 1000, 37 / 1000, 19 / 400, 53 / 1000, 127 / 2000, 77 / 1000, 161 / 2000],
        ds := [639 / 10000000, 4199 / 10000000, 6719 / 10000000, 6357 / 5000000, 2119 / 1250000, 22603 / 10000000, 15069 / 5000000, 8037 / 2000000, 53581 / 10000000, 35721 / 5000000],
        B' := 3318 / 5,
        cert := { m := 1327, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 11), .pdd (13400) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((4, 12), .pdd (8550) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 9), .pdd (103000) { m := 1416, r := 0, t := 1 } 709 4 2 10),
        ((5, 10), .pdd (51100) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((5, 11), .pdd (29400) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((5, 12), .pdd (18800) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 8), .pdd (535000) { m := 1416, r := 0, t := 1 } 709 4 2 10),
        ((6, 9), .pdd (215000) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((6, 10), .pdd (107000) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((6, 11), .pdd (61500) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((6, 12), .pdd (39300) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((7, 7), .pdd (4800000) { m := 1416, r := 3 / 10, t := 2 } 709 4 2025 10000),
        ((7, 8), .pdd (1360000) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((7, 9), .pdd (550000) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((7, 10), .pdd (273000) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((7, 11), .pdd (157000) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((8, 7), .pdd (9520000) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((8, 8), .pdd (2710000) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((8, 9), .pdd (1090000) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((8, 10), .pdd (542000) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((9, 6), .pdd (103000000) { m := 1416, r := 3 / 10, t := 2 } 709 32 25 1000),
        ((9, 7), .pdd (16400000) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((9, 8), .pdd (4660000) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((9, 9), .pdd (1880000) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((10, 6), .pdd (267000000) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((10, 7), .pdd (42200000) { m := 1416, r := 0, t := 1 } 709 0 0 1),
        ((10, 8), .pdd (12000000) { m := 1416, r := 0, t := 1 } 709 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m1_i0_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid1_eighteen_W_G (some B_mid0_eighteen_W_G) caps_18_w9_1 chain_18_G_m1_i0_r7 = true := by
  decide +kernel

def chain_18_G_m1_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 352035914400 / 2281,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000],
    B' := 72029 / 100,
    cert := { m := 1440, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 13046000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 19 / 2000, 3 / 200, 1 / 40, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 127 / 2000],
        ds := [639 / 10000000, 2969 / 10000000, 5389 / 10000000, 10989 / 10000000, 3663 / 2500000, 1221 / 625000, 26049 / 10000000, 34733 / 10000000, 46311 / 10000000],
        B' := 16551 / 25,
        cert := { m := 1324, r := 2 / 25, t := 2 }
      },
      closures := [
        ((1, 17), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 11), .pdd (34700) { m := 1440, r := 0, t := 1 } 721 1 7 10),
        ((4, 12), .pdd (20500) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 10), .pdd (160000) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (83500) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (49400) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 9), .pdd (842000) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (372000) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (195000) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (115000) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (4990000) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (1730000) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (766000) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (401000) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (37500000) { m := 1440, r := 0, t := 1 } 721 1 7 10),
        ((8, 8), .pdd (9020000) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (3130000) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (1380000) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (118000000) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (28500000) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (9890000) { m := 1440, r := 0, t := 1 } 721 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m1_i0_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid1_eighteen_W_G (some B_mid0_eighteen_W_G) caps_18_w9_1 chain_18_G_m1_i0_r8 = true := by
  decide +kernel

def chain_18_G_m1_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 9974350821600 / 2977,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000],
    B' := 17401 / 25,
    cert := { m := 1392, r := 2 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 690600000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 13 / 1000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 73 / 1000],
        ds := [1689 / 10000000, 5069 / 10000000, 733 / 625000, 20187 / 10000000, 6729 / 2500000, 35889 / 10000000, 11963 / 2500000, 63803 / 10000000],
        B' := 14836 / 25,
        cert := { m := 1186, r := 22 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 12), .pdd (1620) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((3, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 10), .pdd (8310) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((4, 11), .pdd (5150) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((4, 12), .pdd (3500) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 9), .pdd (37000) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((5, 10), .pdd (20200) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((5, 11), .pdd (12500) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((5, 12), .pdd (8510) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 8), .pdd (175000) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((6, 9), .pdd (79800) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((6, 10), .pdd (43600) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((6, 11), .pdd (27000) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((6, 12), .pdd (18400) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((7, 7), .pdd (1000000) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((7, 8), .pdd (346000) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((7, 9), .pdd (158000) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((7, 10), .pdd (86200) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((7, 11), .pdd (53400) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((8, 6), .pdd (9050000) { m := 1392, r := 2 / 25, t := 2 } 697 64 15 1000),
        ((8, 7), .pdd (2010000) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((8, 8), .pdd (697000) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((8, 9), .pdd (317000) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((8, 10), .pdd (173000) { m := 1392, r := 0, t := 1 } 697 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m1_i0_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid1_eighteen_W_G (some B_mid0_eighteen_W_G) caps_18_w9_1 chain_18_G_m1_i0_r9 = true := by
  decide +kernel

def chain_18_G_m1_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 142306780409280 / 127,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000],
    B' := 34641 / 50,
    cert := { m := 1385, r := 16 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 51484000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 13 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16],
        ds := [181 / 625000, 1931 / 5000000, 15501 / 10000000, 20669 / 10000000, 27559 / 10000000, 18373 / 5000000, 9799 / 2000000],
        B' := 59449 / 100,
        cert := { m := 1188, r := 49 / 50, t := 6 }
      },
      closures := [
        ((1, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 11), .pdd (2920) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((3, 12), .pdd (1910) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((3, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 9), .pdd (23600) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((4, 10), .pdd (12200) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((4, 11), .pdd (7260) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((4, 12), .pdd (4750) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 8), .pdd (129000) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((5, 9), .pdd (55000) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((5, 10), .pdd (28500) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((5, 11), .pdd (16900) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((5, 12), .pdd (11100) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 7), .pdd (895000) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((6, 8), .pdd (287000) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((6, 9), .pdd (123000) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((6, 10), .pdd (63600) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((6, 11), .pdd (37700) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((6, 12), .pdd (24700) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((7, 7), .pdd (1880000) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((7, 8), .pdd (602000) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((7, 9), .pdd (258000) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((7, 10), .pdd (134000) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((7, 11), .pdd (79300) { m := 1385, r := 0, t := 1 } 693 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m1_i0_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid1_eighteen_W_G (some B_mid0_eighteen_W_G) caps_18_w9_1 chain_18_G_m1_i0_r10 = true := by
  decide +kernel

def chain_18_G_m1_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 88832755229384736 / 25,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000],
    B' := 7063 / 10,
    cert := { m := 1412, r := 3 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 151050000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 13 / 1000, 47 / 2000, 67 / 2000, 173 / 4000, 21 / 400],
        ds := [1689 / 10000000, 5069 / 10000000, 479 / 312500, 21441 / 10000000, 28589 / 10000000, 38119 / 10000000],
        B' := 6207 / 10,
        cert := { m := 1241, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 11), .pdd (8440) { m := 1412, r := 3 / 5, t := 2 } 707 4 175 1000),
        ((3, 12), .pdd (5050) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((3, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 9), .pdd (81800) { m := 1412, r := 0, t := 1 } 707 2 35 100),
        ((4, 10), .pdd (37000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 11), .pdd (19700) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 12), .pdd (11800) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1358, r := 0, t := 1 }),
        ((5, 8), .pdd (514000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((5, 9), .pdd (185000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((5, 10), .pdd (83600) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((5, 11), .pdd (44500) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((5, 12), .pdd (26600) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((5, 13), .dmax { m := 1358, r := 0, t := 1 }),
        ((6, 7), .pdd (4510000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((6, 8), .pdd (1150000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((6, 9), .pdd (412000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((6, 10), .pdd (186000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((6, 11), .pdd (99100) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((6, 12), .pdd (59300) { m := 1412, r := 0, t := 1 } 707 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m1_i0_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid1_eighteen_W_G (some B_mid0_eighteen_W_G) caps_18_w9_1 chain_18_G_m1_i0_r11 = true := by
  decide +kernel

private def Wlo_18_G_m1 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_18_G_m1 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 9

private def capsOf_18_G_m1 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_18_w9_1

private def chainOf_18_G_m1 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_18_G_m1_i0_r5
  | _, 1 => chain_18_G_m1_i0_r6
  | _, 2 => chain_18_G_m1_i0_r7
  | _, 3 => chain_18_G_m1_i0_r8
  | _, 4 => chain_18_G_m1_i0_r9
  | _, 5 => chain_18_G_m1_i0_r10
  | _, _ => chain_18_G_m1_i0_r11

private def ivList_18_G_m1 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_eighteen_W_G_m1
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetI)
    (hprime_divs : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_eighteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 18 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_eighteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_eighteen_W_G primes_eighteen_W_G
    620 16 556 10000 modulus_eighteen_W_G primes_eighteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_eighteen_W_G.toFinset, q) = NQ_eighteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_eighteen_W_G_eq.symm)
  have hdvd : 232792560 * NQ_eighteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_18_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 18) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_eighteen_W_G) (Q := primes_eighteen_W_G.toFinset) (facs := facsBase18)
    (tab := GcdShiftGen.dmaxTable 18) (Mn := StagedCells.sharpM_18)
    (B_mid := B_mid1_eighteen_W_G) (B_prior := (some B_mid0_eighteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_18_ok hdvd GcdShiftGen.checkDmaxTable_18_ok sharpM_18_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_eighteen_W_G_m0 hprev hgenum hprime_divs v hv hprim)
    ivList_18_G_m1 Wlo_18_G_m1 Whi_18_G_m1 capsOf_18_G_m1 (fun _ => Fin 7) chainOf_18_G_m1
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_18_G_m1], by norm_num [Wlo_18_G_m1]; linarith, by norm_num [Whi_18_G_m1]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_18 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_18_zero_4 a hra ha_le; omega
      · have hrow : effCapG_18 5 a ≤ 1199 := effCapG_18_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_18_G_m1 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m1 iv ⟨0, by omega⟩).Dcell = 1199 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 6 a ≤ 73005 := effCapG_18_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_18_G_m1 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m1 iv ⟨1, by omega⟩).Dcell = 73005 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 7 a ≤ 1241081 := effCapG_18_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_18_G_m1 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m1 iv ⟨2, by omega⟩).Dcell = 1241081 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 8 a ≤ 27163265 := effCapG_18_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_18_G_m1 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m1 iv ⟨3, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 9 a ≤ 461775501 := effCapG_18_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_18_G_m1 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m1 iv ⟨4, by omega⟩).Dcell = 461775501 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 10 a ≤ 16470692177 := effCapG_18_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_18_G_m1 iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m1 iv ⟨5, by omega⟩).Dcell = 16470692177 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 11 a ≤ 34271896307633 := effCapG_18_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_18_G_m1 iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m1 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_18_G_m1 iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_18_G_m1 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_18_G_m1 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_18_G_m1_i0_r5 from rfl]; dsimp only [chain_18_G_m1_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (4627 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m1 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_18_G_m1_i0_r6 from rfl]; dsimp only [chain_18_G_m1_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (3671 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m1 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_18_G_m1_i0_r7 from rfl]; dsimp only [chain_18_G_m1_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (290) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m1 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_18_G_m1_i0_r8 from rfl]; dsimp only [chain_18_G_m1_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m1 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_18_G_m1_i0_r9 from rfl]; dsimp only [chain_18_G_m1_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m1 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_18_G_m1_i0_r10 from rfl]; dsimp only [chain_18_G_m1_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (381 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_18_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m1 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_18_G_m1_i0_r11 from rfl]; dsimp only [chain_18_G_m1_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (25 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_18_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_18_w9_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_G_m1, caps_18_w9_1] using hRle) (by simpa [capsOf_18_G_m1, caps_18_w9_1] using hcap_ne) s hs
      simpa [Whi_18_G_m1] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_18_G_m1_i0_r5_ok
      · exact chain_18_G_m1_i0_r6_ok
      · exact chain_18_G_m1_i0_r7_ok
      · exact chain_18_G_m1_i0_r8_ok
      · exact chain_18_G_m1_i0_r9_ok
      · exact chain_18_G_m1_i0_r10_ok
      · exact chain_18_G_m1_i0_r11_ok

def B_mid2_eighteen_W_G : ℚ := 647

def chain_18_G_m2_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 15539040 / 4627,
  Dcell := 1199,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 18908 / 25,
    cert := { m := 1512, r := 16 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1450300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 304, 17 / 1000, 27 / 1000, 33 / 1000, 41 / 1000, 51 / 1000, 121 / 2000, 127 / 2000, 19 / 250, 12 / 133],
        ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 38319 / 50000000, 108049 / 100000000, 72033 / 50000000, 192089 / 100000000, 256119 / 100000000, 341493 / 100000000, 18213 / 4000000, 69743 / 10000000, 472883 / 50000000],
        B' := 73881 / 100,
        cert := { m := 1477, r := 31 / 50, t := 4 }
      },
      closures := [
        ((4, 13), .pdd (264) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 11), .pdd (586) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (550) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 10), .pdd (1770) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (1520) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (1420) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 9), .pdd (4830) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 10), .pdd (3950) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 11), .pdd (3380) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 8), .pdd (12500) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 9), .pdd (9450) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 10), .pdd (7720) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 7), .pdd (36800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 8), .pdd (24800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 9), .pdd (18800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 7), .pdd (102000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 8), .pdd (68700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 6), .pdd (303000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 7), .pdd (167000) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 207060000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 1 / 80, 43 / 2000, 29 / 1000, 41 / 1000, 101 / 2000, 109 / 2000, 127 / 2000, 37 / 500, 161 / 2000, 12 / 133],
        ds := [3419 / 100000000, 6739 / 50000000, 9119 / 20000000, 86413 / 100000000, 57609 / 50000000, 19203 / 12500000, 204833 / 100000000, 273111 / 100000000, 364149 / 100000000, 485533 / 100000000, 323689 / 50000000, 863171 / 100000000],
        B' := 18218 / 25,
        cert := { m := 1457, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 14), .pdd (639 / 5) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 12), .pdd (331) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .pdd (304) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 10), .pdd (1110) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (903) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (809) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 9), .pdd (2720) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 10), .pdd (2070) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (1680) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (1510) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 8), .pdd (8230) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 9), .pdd (5730) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 10), .pdd (4370) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 11), .pdd (3540) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 7), .pdd (36800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 8), .pdd (22300) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 9), .pdd (15500) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 10), .pdd (11800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 7), .pdd (75900) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 8), .pdd (45900) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 9), .pdd (31900) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 6), .pdd (300000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 7), .pdd (143000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 8), .pdd (86500) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 6), .pdd (674000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 7), .pdd (321000) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 67504000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 13 / 1000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 127 / 2000, 161 / 2000, 161 / 2000, 47 / 500],
        ds := [3419 / 100000000, 6739 / 50000000, 25347 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 188441 / 20000000],
        B' := 36061 / 50,
        cert := { m := 1442, r := 11 / 25, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (158) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 10), .pdd (1270) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (993) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (866) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((7, 8), .pdd (12500) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 9), .pdd (8290) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 10), .pdd (6080) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 11), .pdd (4770) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 7), .pdd (39800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 8), .pdd (22600) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 9), .pdd (15000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 10), .pdd (11000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 6), .pdd (402000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 7), .pdd (176000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 8), .pdd (100000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((12, 5), .pdd (7090000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((12, 6), .pdd (1940000) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 29339000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 7 / 500, 3 / 125, 33 / 1000, 83 / 2000, 51 / 1000, 127 / 2000, 143 / 2000, 161 / 2000, 163 / 2000, 13 / 125],
        ds := [3419 / 100000000, 6739 / 50000000, 61493 / 100000000, 95609 / 100000000, 127479 / 100000000, 169973 / 100000000, 226631 / 100000000, 12087 / 4000000, 4029 / 1000000, 537201 / 100000000, 179067 / 25000000, 1669333 / 100000000],
        B' := 71281 / 100,
        cert := { m := 1425, r := 31 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (194) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 11), .pdd (554) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 12), .pdd (474) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .pdd (419) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 8), .pdd (8220) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 9), .pdd (5250) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 10), .pdd (3740) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (2870) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (2450) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 6), .pdd (305000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 7), .pdd (126000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 8), .pdd (68100) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 9), .pdd (43600) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 5), .pdd (7150000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 6), .pdd (1790000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 7), .pdd (738000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((12, 5), .pdd (7840000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((12, 6), .pdd (1960000) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 11525000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 7 / 1000, 17 / 1000, 27 / 1000, 73 / 2000, 99 / 2000, 57 / 1000, 127 / 2000, 161 / 2000, 161 / 2000, 191 / 2000, 13 / 125],
        ds := [3419 / 100000000, 8089 / 50000000, 42829 / 50000000, 114211 / 100000000, 76141 / 50000000, 203043 / 100000000, 10829 / 4000000, 360967 / 100000000, 48129 / 10000000, 16043 / 2500000, 855627 / 100000000, 285209 / 25000000],
        B' := 69881 / 100,
        cert := { m := 1397, r := 31 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 13), .pdd (199) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 11), .pdd (614) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 12), .pdd (513) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .pdd (446) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 9), .pdd (2690) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 10), .pdd (1850) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (1380) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (1150) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 8), .pdd (8200) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 9), .pdd (5030) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 10), .pdd (3470) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (2590) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (2160) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 7), .pdd (37100) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 8), .pdd (19100) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 9), .pdd (11700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 10), .pdd (8070) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 11), .pdd (6030) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 6), .pdd (343000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 7), .pdd (132000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 8), .pdd (67800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 9), .pdd (41600) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 5), .pdd (6994000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 6), .pdd (1590000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 7), .pdd (611000) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 2432400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 19 / 2000, 37 / 2000, 31 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000, 161 / 2000, 187 / 2000, 13 / 125, 13 / 125],
        ds := [3419 / 100000000, 8169 / 25000000, 85329 / 100000000, 113773 / 100000000, 75849 / 50000000, 40453 / 20000000, 269687 / 100000000, 359583 / 100000000, 95889 / 20000000, 639261 / 100000000, 852349 / 100000000, 568233 / 50000000],
        B' := 69283 / 100,
        cert := { m := 1385, r := 33 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 12), .pdd (315) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 13), .pdd (265) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 10), .pdd (1110) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 11), .pdd (790) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 12), .pdd (636) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 9), .pdd (3780) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 10), .pdd (2470) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (1760) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (1420) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 8), .pdd (14200) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 9), .pdd (8150) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 10), .pdd (5320) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (3800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (3060) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 7), .pdd (59700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 8), .pdd (28100) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 9), .pdd (16100) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 10), .pdd (10500) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 11), .pdd (7510) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 6), .pdd (348000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 7), .pdd (119000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 8), .pdd (56000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 9), .pdd (32100) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 10), .pdd (21000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 5), .pdd (7060000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 6), .pdd (1360000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 7), .pdd (466000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 8), .pdd (219000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 5), .pdd (13400000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 6), .pdd (2590000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 7), .pdd (886000) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 1251500000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 19 / 2000, 43 / 2000, 33 / 1000, 21 / 500, 21 / 400, 1 / 16, 293 / 4000, 161 / 2000, 393 / 4000, 13 / 125, 13 / 125],
        ds := [3599 / 100000000, 2031 / 6250000, 85329 / 100000000, 113773 / 100000000, 75849 / 50000000, 40453 / 20000000, 269687 / 100000000, 359583 / 100000000, 95889 / 20000000, 639261 / 100000000, 852349 / 100000000, 568233 / 50000000],
        B' := 34621 / 50,
        cert := { m := 1384, r := 21 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 12), .pdd (320) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 13), .pdd (266) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 10), .pdd (1250) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 11), .pdd (876) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 12), .pdd (694) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (8200) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 9), .pdd (4570) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 10), .pdd (2910) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (2040) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (1620) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 7), .pdd (38300) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 8), .pdd (17400) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 9), .pdd (9670) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 10), .pdd (6170) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (4320) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (3420) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 5), .pdd (9020000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 6), .pdd (1620000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 7), .pdd (528000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 8), .pdd (240000) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 1195500000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 19 / 2000, 43 / 2000, 33 / 1000, 17 / 400, 21 / 400, 1 / 16, 293 / 4000, 161 / 2000, 393 / 4000, 13 / 125, 13 / 125],
        ds := [4899 / 100000000, 7799 / 25000000, 85329 / 100000000, 113773 / 100000000, 75849 / 50000000, 40453 / 20000000, 269687 / 100000000, 359583 / 100000000, 95889 / 20000000, 639261 / 100000000, 852349 / 100000000, 568233 / 50000000],
        B' := 69001 / 100,
        cert := { m := 1380, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (8180) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 9), .pdd (4550) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 10), .pdd (2900) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (2030) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (1600) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 914810000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 19 / 2000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 41 / 500, 393 / 4000, 13 / 125, 13 / 125],
        ds := [639 / 10000000, 2969 / 10000000, 2133 / 2500000, 711 / 625000, 237 / 156250, 809 / 400000, 26967 / 10000000, 35957 / 10000000, 47943 / 10000000, 2557 / 400000, 42617 / 5000000, 56823 / 5000000],
        B' := 68807 / 100,
        cert := { m := 1376, r := 7 / 50, t := 2 }
      },
      closures := [
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (8820) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 9), .pdd (4840) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 10), .pdd (3060) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (2120) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (1670) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((9, 5), .pdd (7030000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 6), .pdd (1220000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 7), .pdd (389000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 8), .pdd (173000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 9), .pdd (95200) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 737350000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 19 / 2000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 13 / 125, 217 / 2000],
        ds := [639 / 10000000, 2969 / 10000000, 2323 / 2500000, 1239 / 1000000, 16521 / 10000000, 22029 / 10000000, 7343 / 2500000, 39163 / 10000000, 26109 / 5000000, 8703 / 1250000, 92833 / 10000000, 61889 / 5000000],
        B' := 34019 / 50,
        cert := { m := 1360, r := 19 / 25, t := 4 }
      },
      closures := [
        ((9, 5), .pdd (7190000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 6), .pdd (1220000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 7), .pdd (383000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 8), .pdd (169000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 9), .pdd (91700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((12, 4), .pdd (1350000000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((12, 5), .pdd (66800000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((12, 6), .pdd (11400000) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 313880000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 23 / 2000, 23 / 1000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 13 / 125, 51 / 400],
        ds := [639 / 10000000, 4649 / 10000000, 5781 / 5000000, 15417 / 10000000, 5139 / 2500000, 1713 / 625000, 571 / 156250, 24363 / 5000000, 8121 / 1250000, 2707 / 312500, 115499 / 10000000, 54397 / 2500000],
        B' := 65357 / 100,
        cert := { m := 1307, r := 7 / 50, t := 2 }
      },
      closures := [
        ((2, 14), .pdd (130) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (559) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 12), .pdd (429) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 13), .pdd (346) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 9), .pdd (3020) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 10), .pdd (1840) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 11), .pdd (1240) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 12), .pdd (947) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((12, 4), .pdd (1340000000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((12, 5), .pdd (58100000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((12, 6), .pdd (9040000) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 15959000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000, 13 / 100],
        ds := [1689 / 10000000, 9909 / 10000000, 13213 / 10000000, 8809 / 5000000, 23491 / 10000000, 15661 / 5000000, 41763 / 10000000, 13921 / 2500000, 37123 / 5000000, 19799 / 2000000, 65997 / 5000000, 175993 / 10000000],
        B' := 62911 / 100,
        cert := { m := 1258, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 12), .pdd (167 / 5) { m := 1307, r := 0, t := 1 } 654 0 0 1),
        ((2, 13), .pdd (61 / 2) { m := 1307, r := 0, t := 1 } 654 0 0 1),
        ((2, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (497 / 5) { m := 1307, r := 0, t := 1 } 654 0 0 1),
        ((3, 12), .pdd (441 / 5) { m := 1307, r := 0, t := 1 } 654 0 0 1),
        ((3, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((11, 4), .pdd (3740000) { m := 1307, r := 0, t := 1 } 654 0 0 1),
        ((11, 5), .pdd (626000) { m := 1307, r := 0, t := 1 } 654 0 0 1),
        ((11, 6), .pdd (219000) { m := 1307, r := 0, t := 1 } 654 0 0 1),
        ((11, 7), .pdd (110000) { m := 1307, r := 0, t := 1 } 654 0 0 1),
        ((12, 4), .pdd (5650000) { m := 1307, r := 0, t := 1 } 654 0 0 1),
        ((12, 5), .pdd (946000) { m := 1307, r := 0, t := 1 } 654 0 0 1),
        ((12, 6), .pdd (331000) { m := 1307, r := 0, t := 1 } 654 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m2_i0_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid2_eighteen_W_G (some B_mid1_eighteen_W_G) caps_18_w9_1 chain_18_G_m2_i0_r5 = true := by
  decide +kernel

def chain_18_G_m2_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 946144800 / 3671,
  Dcell := 73005,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000],
    B' := 75529 / 100,
    cert := { m := 1510, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 1025500000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 304, 17 / 1000, 27 / 1000, 33 / 1000, 41 / 1000, 51 / 1000, 119 / 2000, 127 / 2000, 3 / 40],
        ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 38319 / 50000000, 108049 / 100000000, 72033 / 50000000, 192089 / 100000000, 256119 / 100000000, 341493 / 100000000, 18213 / 4000000, 159259 / 25000000],
        B' := 36837 / 50,
        cert := { m := 1473, r := 12 / 25, t := 4 }
      },
      closures := [
        ((4, 13), .pdd (284) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 11), .pdd (638) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (596) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 10), .pdd (1820) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (1650) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (1540) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 9), .pdd (4710) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 10), .pdd (4050) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 11), .pdd (3680) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 8), .pdd (12100) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 9), .pdd (9210) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 10), .pdd (7920) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 7), .pdd (37500) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 8), .pdd (25400) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 9), .pdd (19300) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 7), .pdd (98400) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 8), .pdd (66700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 6), .pdd (306000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 7), .pdd (170000) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 130540000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 13 / 1000, 43 / 2000, 3 / 100, 41 / 1000, 51 / 1000, 109 / 2000, 127 / 2000, 37 / 500, 161 / 2000],
        ds := [3419 / 100000000, 6739 / 50000000, 25347 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000],
        B' := 7183 / 10,
        cert := { m := 1436, r := 3 / 5, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 14), .pdd (135) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 12), .pdd (370) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .pdd (337) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 10), .pdd (1120) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (958) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (852) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 9), .pdd (2760) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 10), .pdd (2210) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (1890) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (1680) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 8), .pdd (8160) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 9), .pdd (5680) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 10), .pdd (4540) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 11), .pdd (3890) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 7), .pdd (37500) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 8), .pdd (22600) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 9), .pdd (15700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 10), .pdd (12600) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 7), .pdd (77200) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 8), .pdd (46600) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 9), .pdd (32400) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 6), .pdd (306000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 7), .pdd (146000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 8), .pdd (87800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 6), .pdd (688000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 7), .pdd (327000) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 16832000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 2 / 125, 53 / 2000, 33 / 1000, 17 / 400, 51 / 1000, 127 / 2000, 147 / 2000, 161 / 2000, 167 / 2000],
        ds := [3419 / 100000000, 6739 / 50000000, 75001 / 100000000, 50001 / 50000000, 133337 / 100000000, 177783 / 100000000, 47409 / 20000000, 15803 / 5000000, 210707 / 50000000, 280943 / 50000000, 374591 / 50000000],
        B' := 35501 / 50,
        cert := { m := 1420, r := 1 / 25, t := 2 }
      },
      closures := [
        ((3, 13), .pdd (1913 / 10) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 11), .pdd (558) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 12), .pdd (472) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .pdd (413) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 10), .pdd (1800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (1460) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (1230) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 8), .pdd (8240) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 9), .pdd (5240) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 10), .pdd (3900) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (3150) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (2670) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 7), .pdd (61400) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 8), .pdd (33000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 9), .pdd (21000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 10), .pdd (15600) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 6), .pdd (300000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 7), .pdd (122000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 8), .pdd (65800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 9), .pdd (41900) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 6), .pdd (668000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 7), .pdd (273000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 8), .pdd (147000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 5), .pdd (7080000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 6), .pdd (1750000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 7), .pdd (714000) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 6704600000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 1 / 125, 17 / 1000, 27 / 1000, 3 / 80, 101 / 2000, 117 / 2000, 127 / 2000, 161 / 2000, 161 / 2000, 97 / 1000],
        ds := [3419 / 100000000, 22177 / 100000000, 89991 / 100000000, 7947 / 6250000, 2649 / 1562500, 883 / 390625, 150699 / 50000000, 80373 / 20000000, 26791 / 5000000, 714427 / 100000000, 585691 / 50000000],
        B' := 34237 / 50,
        cert := { m := 1369, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 13), .pdd (224) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 11), .pdd (707) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 12), .pdd (586) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 9), .pdd (2670) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 10), .pdd (1930) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (1520) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (1260) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 8), .pdd (8240) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 9), .pdd (5030) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 10), .pdd (3630) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (2860) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (2370) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 7), .pdd (36800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 8), .pdd (18800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 9), .pdd (11500) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 10), .pdd (8270) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 11), .pdd (6510) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 6), .pdd (365000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 7), .pdd (139000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 8), .pdd (71000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 9), .pdd (43400) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 5), .pdd (7100000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 6), .pdd (1590000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 7), .pdd (607000) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 404270000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 21 / 2000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 13 / 125],
        ds := [639 / 10000000, 3769 / 10000000, 2317 / 2000000, 15447 / 10000000, 20597 / 10000000, 27463 / 10000000, 18309 / 5000000, 1953 / 400000, 65101 / 10000000, 43401 / 5000000, 14467 / 1250000],
        B' := 65991 / 100,
        cert := { m := 1319, r := 41 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 14), .pdd (129) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 12), .pdd (426) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 13), .pdd (346) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 10), .pdd (1640) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 11), .pdd (1190) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 12), .pdd (924) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (10300) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 9), .pdd (5560) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 10), .pdd (3630) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (2640) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (2050) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 7), .pdd (52600) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 8), .pdd (23000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 9), .pdd (12400) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 10), .pdd (8100) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (5890) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (4560) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 7), .pdd (111000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 8), .pdd (48200) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 9), .pdd (26000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 10), .pdd (17000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 11), .pdd (12400) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 6), .pdd (715000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 7), .pdd (221000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 8), .pdd (96100) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 9), .pdd (51900) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 10), .pdd (33900) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 5), .pdd (8040000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 6), .pdd (1340000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 7), .pdd (415000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 8), .pdd (181000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 9), .pdd (97600) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 5), .pdd (14100000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 6), .pdd (2360000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 7), .pdd (727000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 8), .pdd (317000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 5), .pdd (31900000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 6), .pdd (5330000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((11, 7), .pdd (1640000) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 25611000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 17 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000],
        ds := [1689 / 10000000, 9869 / 10000000, 6753 / 5000000, 2251 / 1250000, 24011 / 10000000, 6403 / 2000000, 42687 / 10000000, 56917 / 10000000, 7589 / 1000000, 101187 / 10000000, 134917 / 10000000],
        B' := 15752 / 25,
        cert := { m := 1260, r := 4 / 25, t := 2 }
      },
      closures := [
        ((1, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 13), .pdd (91 / 2) { m := 1319, r := 0, t := 1 } 660 0 0 1),
        ((2, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (158) { m := 1319, r := 0, t := 1 } 660 0 0 1),
        ((3, 12), .pdd (135) { m := 1319, r := 0, t := 1 } 660 0 0 1),
        ((3, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 9), .pdd (632) { m := 1319, r := 0, t := 1 } 660 0 0 1),
        ((4, 10), .pdd (480) { m := 1319, r := 0, t := 1 } 660 0 0 1),
        ((4, 11), .pdd (393) { m := 1319, r := 0, t := 1 } 660 0 0 1),
        ((4, 12), .pdd (336) { m := 1319, r := 0, t := 1 } 660 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((11, 4), .pdd (12700000) { m := 1319, r := 0, t := 1 } 660 0 0 1),
        ((11, 5), .pdd (1560000) { m := 1319, r := 0, t := 1 } 660 0 0 1),
        ((11, 6), .pdd (452000) { m := 1319, r := 0, t := 1 } 660 0 0 1),
        ((11, 7), .pdd (201000) { m := 1319, r := 0, t := 1 } 660 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m2_i0_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid2_eighteen_W_G (some B_mid1_eighteen_W_G) caps_18_w9_1 chain_18_G_m2_i0_r6 = true := by
  decide +kernel

def chain_18_G_m2_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 804220488 / 145,
  Dcell := 1241081,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000],
    B' := 73859 / 100,
    cert := { m := 1477, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 126710000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 13 / 1000, 43 / 2000, 3 / 100, 41 / 1000, 97 / 2000, 103 / 2000, 127 / 2000, 7 / 100],
        ds := [3419 / 100000000, 6739 / 50000000, 25347 / 50000000, 97161 / 100000000, 129549 / 100000000, 172733 / 100000000, 230311 / 100000000, 153541 / 50000000, 409443 / 100000000, 136481 / 25000000],
        B' := 69893 / 100,
        cert := { m := 1397, r := 43 / 50, t := 6 }
      },
      closures := [
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 14), .pdd (135) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 12), .pdd (369) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .pdd (337) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 10), .pdd (1110) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (956) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (850) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 9), .pdd (2700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 10), .pdd (2200) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (1890) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (1680) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 8), .pdd (8320) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 9), .pdd (6280) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 10), .pdd (5120) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 11), .pdd (4390) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 7), .pdd (36800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 8), .pdd (23900) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 9), .pdd (18000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 10), .pdd (14700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 7), .pdd (64700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 8), .pdd (42000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 9), .pdd (31700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 6), .pdd (302000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 7), .pdd (148000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 8), .pdd (96200) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 1545700000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 19 / 2000, 41 / 2000, 4 / 125, 41 / 1000, 51 / 1000, 1 / 16, 143 / 2000, 161 / 2000, 87 / 1000],
        ds := [3419 / 100000000, 8169 / 25000000, 55461 / 50000000, 147897 / 100000000, 197197 / 100000000, 26293 / 10000000, 175287 / 50000000, 467433 / 100000000, 155811 / 25000000, 830993 / 100000000],
        B' := 13149 / 20,
        cert := { m := 1314, r := 9 / 10, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 12), .pdd (312) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 13), .pdd (261) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 10), .pdd (1110) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 11), .pdd (839) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 12), .pdd (672) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 9), .pdd (3700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 10), .pdd (2580) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (1950) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (1560) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 8), .pdd (12800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 9), .pdd (7980) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 10), .pdd (5570) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (4220) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (3370) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 7), .pdd (50000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 8), .pdd (25300) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 9), .pdd (15800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 10), .pdd (11000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 11), .pdd (8340) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 6), .pdd (303000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 7), .pdd (107000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 8), .pdd (54000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 9), .pdd (33700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 10), .pdd (23500) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 6), .pdd (632000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 7), .pdd (223000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 8), .pdd (113000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 9), .pdd (70200) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 5), .pdd (7100000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 6), .pdd (1430000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 7), .pdd (503000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((10, 8), .pdd (255000) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 15389000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000],
        ds := [1689 / 10000000, 10211 / 10000000, 111 / 80000, 37 / 20000, 24667 / 10000000, 3289 / 1000000, 21927 / 5000000, 58473 / 10000000, 19491 / 2500000, 6497 / 625000],
        B' := 6167 / 10,
        cert := { m := 1233, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 12), .pdd (233 / 5) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((2, 13), .pdd (413 / 10) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((2, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (143) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((3, 12), .pdd (123) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((3, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 9), .pdd (545) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((4, 10), .pdd (428) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((4, 11), .pdd (355) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((4, 12), .pdd (306) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (1750) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((5, 9), .pdd (1270) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((5, 10), .pdd (997) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((5, 11), .pdd (827) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((5, 12), .pdd (713) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 7), .pdd (6250) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((6, 8), .pdd (3900) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((6, 9), .pdd (2830) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((6, 10), .pdd (2220) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((6, 11), .pdd (1840) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((6, 12), .pdd (1590) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((8, 6), .pdd (55000) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((8, 7), .pdd (26200) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((8, 8), .pdd (16300) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((8, 9), .pdd (11900) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((8, 10), .pdd (9310) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((9, 5), .pdd (322000) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((9, 6), .pdd (103000) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((9, 7), .pdd (49200) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((9, 8), .pdd (30700) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((9, 9), .pdd (22300) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((10, 5), .pdd (565000) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((10, 6), .pdd (181000) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((10, 7), .pdd (86200) { m := 1314, r := 0, t := 1 } 658 0 0 1),
        ((10, 8), .pdd (53800) { m := 1314, r := 0, t := 1 } 658 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m2_i0_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid2_eighteen_W_G (some B_mid1_eighteen_W_G) caps_18_w9_1 chain_18_G_m2_i0_r7 = true := by
  decide +kernel

def chain_18_G_m2_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 352035914400 / 2281,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000],
    B' := 72029 / 100,
    cert := { m := 1440, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 13046000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 33 / 2000, 27 / 1000, 33 / 1000, 21 / 500, 51 / 1000, 127 / 2000, 17 / 250],
        ds := [3419 / 100000000, 6739 / 50000000, 9199 / 10000000, 25123 / 20000000, 167487 / 100000000, 55829 / 25000000, 59551 / 20000000, 397007 / 100000000, 529343 / 100000000],
        B' := 33137 / 50,
        cert := { m := 1325, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 13), .pdd (193) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 11), .pdd (572) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 12), .pdd (482) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .pdd (421) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 10), .pdd (1910) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (1530) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (1290) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 8), .pdd (8190) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 9), .pdd (5610) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 10), .pdd (4230) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (3400) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (2870) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 8), .pdd (17700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 9), .pdd (12100) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 10), .pdd (9160) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 11), .pdd (7370) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 7), .pdd (54300) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 8), .pdd (32000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 9), .pdd (21900) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 10), .pdd (16500) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 6), .pdd (300000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 7), .pdd (138000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 8), .pdd (81600) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((9, 9), .pdd (55900) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    },
    {
      lamPrev := 21797000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 17 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200],
        ds := [1689 / 10000000, 9869 / 10000000, 3561 / 2500000, 1187 / 625000, 25323 / 10000000, 6753 / 2000000, 2251 / 500000, 60027 / 10000000, 20009 / 2500000],
        B' := 60419 / 100,
        cert := { m := 1208, r := 19 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 13), .pdd (583 / 10) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((2, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (213) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((3, 12), .pdd (177) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((3, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 9), .pdd (898) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((4, 10), .pdd (668) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((4, 11), .pdd (530) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((4, 12), .pdd (440) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (3090) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((5, 9), .pdd (2090) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((5, 10), .pdd (1560) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((5, 11), .pdd (1230) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((5, 12), .pdd (1030) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 7), .pdd (11800) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((6, 8), .pdd (6900) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((6, 9), .pdd (4670) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((6, 10), .pdd (3470) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((6, 11), .pdd (2750) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((6, 12), .pdd (2290) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((7, 7), .pdd (24700) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((7, 8), .pdd (14500) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((7, 9), .pdd (9810) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((7, 10), .pdd (7290) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((7, 11), .pdd (5780) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((8, 6), .pdd (106000) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((8, 7), .pdd (49300) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((8, 8), .pdd (28900) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((8, 9), .pdd (19500) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((8, 10), .pdd (14500) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((9, 5), .pdd (679000) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((9, 6), .pdd (199000) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((9, 7), .pdd (92700) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((9, 8), .pdd (54300) { m := 1325, r := 0, t := 1 } 663 0 0 1),
        ((9, 9), .pdd (36800) { m := 1325, r := 0, t := 1 } 663 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m2_i0_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid2_eighteen_W_G (some B_mid1_eighteen_W_G) caps_18_w9_1 chain_18_G_m2_i0_r8 = true := by
  decide +kernel

def chain_18_G_m2_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 9974350821600 / 2977,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000],
    B' := 17401 / 25,
    cert := { m := 1392, r := 2 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 690600000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 19 / 2000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000],
        ds := [639 / 10000000, 2969 / 10000000, 7439 / 5000000, 10169 / 5000000, 13559 / 5000000, 18079 / 5000000, 48211 / 10000000, 32141 / 5000000],
        B' := 15113 / 25,
        cert := { m := 1209, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 12), .pdd (359) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 13), .pdd (296) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 10), .pdd (1340) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 11), .pdd (991) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 12), .pdd (779) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 9), .pdd (4770) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 10), .pdd (3250) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (2410) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (1890) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 8), .pdd (17100) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 9), .pdd (10300) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 10), .pdd (7010) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (5190) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (4080) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 7), .pdd (67300) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 8), .pdd (33800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 9), .pdd (20400) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 10), .pdd (13900) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 11), .pdd (10300) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 6), .pdd (362000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 7), .pdd (134000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 8), .pdd (67300) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 9), .pdd (40600) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((8, 10), .pdd (27600) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m2_i0_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid2_eighteen_W_G (some B_mid1_eighteen_W_G) caps_18_w9_1 chain_18_G_m2_i0_r9 = true := by
  decide +kernel

def chain_18_G_m2_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 142306780409280 / 127,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000],
    B' := 34641 / 50,
    cert := { m := 1385, r := 16 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 51484000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16],
        ds := [1439 / 10000000, 6969 / 10000000, 1533 / 1000000, 20441 / 10000000, 5451 / 2000000, 1817 / 500000, 24227 / 5000000],
        B' := 59597 / 100,
        cert := { m := 1191, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 13), .pdd (194) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((2, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (785) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 12), .pdd (580) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 13), .pdd (453) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 9), .pdd (4560) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 10), .pdd (2840) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 11), .pdd (1950) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 12), .pdd (1440) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (19700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 9), .pdd (10600) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 10), .pdd (6620) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (4550) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (3360) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 7), .pdd (101000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 8), .pdd (44000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 9), .pdd (23700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 10), .pdd (14700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (10100) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (7500) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 7), .pdd (213000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 8), .pdd (92400) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 9), .pdd (49800) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 10), .pdd (31000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((7, 11), .pdd (21300) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m2_i0_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid2_eighteen_W_G (some B_mid1_eighteen_W_G) caps_18_w9_1 chain_18_G_m2_i0_r10 = true := by
  decide +kernel

def chain_18_G_m2_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 88832755229384736 / 25,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000],
    B' := 7063 / 10,
    cert := { m := 1412, r := 3 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 151050000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 13 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400],
        ds := [639 / 10000000, 6119 / 10000000, 3991 / 2500000, 10643 / 5000000, 14191 / 5000000, 37843 / 10000000],
        B' := 31379 / 50,
        cert := { m := 1255, r := 4 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 14), .pdd (133) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (571) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 12), .pdd (434) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 13), .pdd (347) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 9), .pdd (3090) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 10), .pdd (2000) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 11), .pdd (1420) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 12), .pdd (1080) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (12700) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 9), .pdd (7200) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 10), .pdd (4660) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 11), .pdd (3310) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 12), .pdd (2520) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 7), .pdd (61300) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 8), .pdd (28400) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 9), .pdd (16100) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 10), .pdd (10400) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 11), .pdd (7380) { m := 1358, r := 0, t := 1 } 679 0 0 1),
        ((6, 12), .pdd (5610) { m := 1358, r := 0, t := 1 } 679 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m2_i0_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid2_eighteen_W_G (some B_mid1_eighteen_W_G) caps_18_w9_1 chain_18_G_m2_i0_r11 = true := by
  decide +kernel

private def Wlo_18_G_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_18_G_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 9

private def capsOf_18_G_m2 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_18_w9_1

private def chainOf_18_G_m2 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_18_G_m2_i0_r5
  | _, 1 => chain_18_G_m2_i0_r6
  | _, 2 => chain_18_G_m2_i0_r7
  | _, 3 => chain_18_G_m2_i0_r8
  | _, 4 => chain_18_G_m2_i0_r9
  | _, 5 => chain_18_G_m2_i0_r10
  | _, _ => chain_18_G_m2_i0_r11

private def ivList_18_G_m2 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_eighteen_W_G_m2
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetI)
    (hprime_divs : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_eighteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 18 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_eighteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_eighteen_W_G primes_eighteen_W_G
    620 16 556 10000 modulus_eighteen_W_G primes_eighteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_eighteen_W_G.toFinset, q) = NQ_eighteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_eighteen_W_G_eq.symm)
  have hdvd : 232792560 * NQ_eighteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_18_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 18) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_eighteen_W_G) (Q := primes_eighteen_W_G.toFinset) (facs := facsBase18)
    (tab := GcdShiftGen.dmaxTable 18) (Mn := StagedCells.sharpM_18)
    (B_mid := B_mid2_eighteen_W_G) (B_prior := (some B_mid1_eighteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_18_ok hdvd GcdShiftGen.checkDmaxTable_18_ok sharpM_18_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_eighteen_W_G_m1 hprev hgenum hprime_divs v hv hprim)
    ivList_18_G_m2 Wlo_18_G_m2 Whi_18_G_m2 capsOf_18_G_m2 (fun _ => Fin 7) chainOf_18_G_m2
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_18_G_m2], by norm_num [Wlo_18_G_m2]; linarith, by norm_num [Whi_18_G_m2]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_18 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_18_zero_4 a hra ha_le; omega
      · have hrow : effCapG_18 5 a ≤ 1199 := effCapG_18_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_18_G_m2 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m2 iv ⟨0, by omega⟩).Dcell = 1199 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 6 a ≤ 73005 := effCapG_18_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_18_G_m2 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m2 iv ⟨1, by omega⟩).Dcell = 73005 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 7 a ≤ 1241081 := effCapG_18_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_18_G_m2 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m2 iv ⟨2, by omega⟩).Dcell = 1241081 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 8 a ≤ 27163265 := effCapG_18_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_18_G_m2 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m2 iv ⟨3, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 9 a ≤ 461775501 := effCapG_18_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_18_G_m2 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m2 iv ⟨4, by omega⟩).Dcell = 461775501 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 10 a ≤ 16470692177 := effCapG_18_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_18_G_m2 iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m2 iv ⟨5, by omega⟩).Dcell = 16470692177 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 11 a ≤ 34271896307633 := effCapG_18_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_18_G_m2 iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m2 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_18_G_m2 iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_18_G_m2 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_18_G_m2 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_18_G_m2_i0_r5 from rfl]; dsimp only [chain_18_G_m2_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (4627 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m2 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_18_G_m2_i0_r6 from rfl]; dsimp only [chain_18_G_m2_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (3671 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m2 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_18_G_m2_i0_r7 from rfl]; dsimp only [chain_18_G_m2_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (290) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m2 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_18_G_m2_i0_r8 from rfl]; dsimp only [chain_18_G_m2_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m2 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_18_G_m2_i0_r9 from rfl]; dsimp only [chain_18_G_m2_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m2 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_18_G_m2_i0_r10 from rfl]; dsimp only [chain_18_G_m2_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (381 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_18_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m2 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_18_G_m2_i0_r11 from rfl]; dsimp only [chain_18_G_m2_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (25 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_18_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_18_w9_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_G_m2, caps_18_w9_1] using hRle) (by simpa [capsOf_18_G_m2, caps_18_w9_1] using hcap_ne) s hs
      simpa [Whi_18_G_m2] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_18_G_m2_i0_r5_ok
      · exact chain_18_G_m2_i0_r6_ok
      · exact chain_18_G_m2_i0_r7_ok
      · exact chain_18_G_m2_i0_r8_ok
      · exact chain_18_G_m2_i0_r9_ok
      · exact chain_18_G_m2_i0_r10_ok
      · exact chain_18_G_m2_i0_r11_ok

def B_mid3_eighteen_W_G : ℚ := 626

def chain_18_G_m3_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 15539040 / 4627,
  Dcell := 1199,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 18908 / 25,
    cert := { m := 1512, r := 16 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1450300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 304, 17 / 1000, 27 / 1000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 127 / 2000, 161 / 2000, 12 / 133],
        ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 38319 / 50000000, 108049 / 100000000, 72033 / 50000000, 192089 / 100000000, 256119 / 100000000, 341493 / 100000000, 18213 / 4000000, 352113 / 50000000, 938969 / 100000000],
        B' := 36939 / 50,
        cert := { m := 1477, r := 14 / 25, t := 4 }
      },
      closures := [
        ((4, 13), .pdd (197 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .pdd (116 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (53 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (163 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .pdd (393 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (573 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (343 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (423 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (103) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (128) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (153) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (157) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (202) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (250) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (199) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (269) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (346) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (641) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (867) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (585) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (844) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 206540000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 31 / 1000, 41 / 1000, 51 / 1000, 3 / 50, 127 / 2000, 161 / 2000, 161 / 2000, 91 / 1000],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 17559 / 20000000, 5853 / 5000000, 1951 / 1250000, 208107 / 100000000, 69369 / 25000000, 369969 / 100000000, 123323 / 25000000, 657723 / 100000000, 175393 / 20000000],
        B' := 18183 / 25,
        cert := { m := 1454, r := 16 / 25, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (111 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .pdd (25 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (98 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (227 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((5, 10), .pdd (321 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (363 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (427 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .pdd (99 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (583 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (336 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (759 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (447 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (102) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (120) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (138) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (156) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (178) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (215) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (254) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (293) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (540) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (672) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (815) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 5), .pdd (2360) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 6), .pdd (2980) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 57762000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 9 / 400, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 9 / 125, 161 / 2000, 169 / 2000, 13 / 125],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 25849 / 25000000, 68931 / 50000000, 22977 / 12500000, 7659 / 3125000, 65357 / 20000000, 217857 / 50000000, 72619 / 12500000, 774603 / 100000000, 183769 / 12500000],
        B' := 71089 / 100,
        cert := { m := 1421, r := 39 / 50, t := 4 }
      },
      closures := [
        ((4, 11), .pdd (113 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (129 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (291 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((5, 10), .pdd (43) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (469 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (107 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .pdd (302 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (269) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (303) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (338) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (373) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (505) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (572) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (645) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (719) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 5), .pdd (2380) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (2640) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (2990) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 5), .pdd (3000) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 6), .pdd (3320) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 9310600000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 27 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 137 / 2000, 161 / 2000, 43 / 500, 13 / 125, 13 / 125],
        ds := [3419 / 100000000, 6739 / 50000000, 5357 / 6250000, 114283 / 100000000, 76189 / 50000000, 203171 / 100000000, 54179 / 20000000, 180597 / 50000000, 60199 / 12500000, 642123 / 100000000, 214041 / 25000000, 71347 / 6250000],
        B' := 3502 / 5,
        cert := { m := 1400, r := 4 / 5, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 13), .pdd (78 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .pdd (169 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 11), .pdd (59 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (161 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (35) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((5, 9), .pdd (101 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (523 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (541 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (591 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .pdd (643 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (106) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (109) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (113) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (117) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (128) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (206) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (209) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (216) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (223) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (231) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 6), .pdd (501) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (494) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (503) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (518) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (536) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (926) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (915) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (931) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (959) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 5), .pdd (2390) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (2180) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (2150) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (2190) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 5), .pdd (3380) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (3090) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (3050) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 2901400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 17 / 2000, 39 / 2000, 13 / 400, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000, 161 / 2000, 393 / 4000, 13 / 125, 21 / 200],
        ds := [3419 / 100000000, 25477 / 100000000, 17427 / 20000000, 116181 / 100000000, 154909 / 100000000, 103273 / 50000000, 55079 / 20000000, 183597 / 50000000, 489593 / 100000000, 652791 / 100000000, 217597 / 25000000, 580259 / 50000000],
        B' := 34659 / 50,
        cert := { m := 1386, r := 9 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (931 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 12), .pdd (169 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (179 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .pdd (19) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 10), .pdd (317 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (317 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (169 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (359 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((8, 6), .pdd (765) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (692) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (660) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (646) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (641) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 5), .pdd (3120) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (2520) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (2280) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (2170) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 4), .pdd (31200) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 5), .pdd (19000) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 6), .pdd (15300) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 1301800000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 19 / 2000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 13 / 125, 61 / 500],
        ds := [3419 / 100000000, 8169 / 25000000, 58041 / 50000000, 154777 / 100000000, 20637 / 10000000, 275161 / 100000000, 183441 / 50000000, 61147 / 12500000, 130447 / 20000000, 869647 / 100000000, 115953 / 10000000, 1627037 / 100000000],
        B' := 66467 / 100,
        cert := { m := 1329, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (51 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 12), .pdd (94 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (197 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .pdd (41 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 10), .pdd (40) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (391 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (204 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (213 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((5, 8), .pdd (969 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (458 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (442 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (173 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (903 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((6, 7), .pdd (237) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (216) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (204) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (197) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (193) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (201) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 5), .pdd (2950) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (2190) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (1870) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (1700) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (1610) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 4), .pdd (31200) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 5), .pdd (16800) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 6), .pdd (12400) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 54774000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 17 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000, 13 / 100],
        ds := [639 / 10000000, 397 / 400000, 6617 / 5000000, 8823 / 5000000, 2941 / 1250000, 31371 / 10000000, 10457 / 2500000, 55771 / 10000000, 37181 / 5000000, 1983 / 200000, 661 / 50000, 176267 / 10000000],
        B' := 6377 / 10,
        cert := { m := 1275, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 13), .pdd (67 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 14), .pdd (133 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 11), .pdd (37) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 12), .pdd (357 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (35) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 9), .pdd (119) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 10), .pdd (103) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (919 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (889 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((11, 4), .pdd (192000) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 5), .pdd (62500) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (33300) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (22400) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 4), .pdd (290000) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 5), .pdd (94400) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 6), .pdd (50300) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 2736700000000000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000, 13 / 100],
        ds := [1959 / 10000000, 1981 / 2000000, 13207 / 10000000, 1761 / 1000000, 23481 / 10000000, 31309 / 10000000, 20873 / 5000000, 27831 / 5000000, 74217 / 10000000, 24739 / 2500000, 65971 / 5000000, 175923 / 10000000],
        B' := 62781 / 100,
        cert := { m := 1255, r := 31 / 50, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (239 / 50) { m := 1275, r := 0, t := 1 } 638 1 3 10),
        ((1, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 12), .pdd (131 / 10) { m := 1275, r := 0, t := 1 } 638 0 0 1),
        ((2, 13), .pdd (129 / 10) { m := 1275, r := 0, t := 1 } 638 0 0 1),
        ((2, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 912340000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000, 13 / 100],
        ds := [1531 / 5000000, 8839 / 10000000, 13207 / 10000000, 1761 / 1000000, 23481 / 10000000, 7827 / 2500000, 2609 / 625000, 55659 / 10000000, 74213 / 10000000, 98951 / 10000000, 26387 / 2000000, 87957 / 5000000],
        B' := 31241 / 50,
        cert := { m := 1249, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (279 / 100) { m := 1255, r := 0, t := 1 } 628 0 0 1),
        ((1, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1252, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_G_m3_i0_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid3_eighteen_W_G (some B_mid2_eighteen_W_G) caps_18_w9_1 chain_18_G_m3_i0_r5 = true := by
  decide +kernel

def chain_18_G_m3_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 946144800 / 3671,
  Dcell := 73005,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000],
    B' := 75529 / 100,
    cert := { m := 1510, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 1025500000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 304, 7 / 400, 27 / 1000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 127 / 2000, 161 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 80811 / 100000000, 26937 / 25000000, 28733 / 20000000, 95777 / 50000000, 127703 / 50000000, 170271 / 50000000, 56757 / 12500000, 489551 / 50000000],
        B' := 36627 / 50,
        cert := { m := 1465, r := 2 / 25, t := 2 }
      },
      closures := [
        ((4, 12), .pdd (17) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (102 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .pdd (239 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (144 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (177 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .pdd (423 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (294 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (747 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (917 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (101) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (131) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (166) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (153) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (197) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (256) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (192) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (261) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (337) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (620) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (842) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (562) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (816) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 81906000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 127 / 2000, 161 / 2000, 161 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000],
        B' := 35957 / 50,
        cert := { m := 1438, r := 7 / 25, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (68 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 12), .pdd (124 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (141 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((5, 10), .pdd (177 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (209 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (242 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .pdd (55) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (139 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (827 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (488 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (113) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (124) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (143) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (170) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (201) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (190) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (224) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (258) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (307) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (702) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (843) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (993) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 18470000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 33 / 2000, 27 / 1000, 67 / 2000, 23 / 500, 27 / 500, 127 / 2000, 161 / 2000, 161 / 2000, 19 / 200],
        ds := [3419 / 100000000, 6739 / 50000000, 9199 / 10000000, 15937 / 12500000, 33999 / 20000000, 11333 / 5000000, 151107 / 50000000, 50369 / 12500000, 53727 / 10000000, 17909 / 2500000, 508899 / 50000000],
        B' := 17253 / 25,
        cert := { m := 1380, r := 6 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 13), .pdd (27 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .pdd (74 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 11), .pdd (239 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (133 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (147 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((5, 9), .pdd (244 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (276 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (312 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (348 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((6, 8), .pdd (85) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (919 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (104) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (117) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (131) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (179) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (194) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (209) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (236) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (267) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (518) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (556) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (602) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (651) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 5), .pdd (2390) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (2450) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (2630) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 734900000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 19 / 2000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 13 / 125],
        ds := [3419 / 100000000, 8169 / 25000000, 58041 / 50000000, 154777 / 100000000, 20637 / 10000000, 275161 / 100000000, 183441 / 50000000, 61147 / 12500000, 130447 / 20000000, 869647 / 100000000, 115953 / 10000000],
        B' := 66667 / 100,
        cert := { m := 1333, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (57 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 12), .pdd (108 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (112 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .pdd (231 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 10), .pdd (44) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (227 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (469 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (97 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((5, 8), .pdd (103) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (193 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (487 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (104) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((6, 7), .pdd (254) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (229) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (215) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (217) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (224) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (231) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (533) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (482) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (452) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (456) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (471) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 6), .pdd (1260) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (1060) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (960) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (901) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (909) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 5), .pdd (3240) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (2370) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (2000) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (1810) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (1700) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 5), .pdd (5680) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (4150) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (3500) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (3160) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 5), .pdd (12800) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (9390) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (7910) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 54263000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 17 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000],
        ds := [639 / 10000000, 2029 / 2000000, 13527 / 10000000, 4509 / 2500000, 1503 / 625000, 6413 / 2000000, 21377 / 5000000, 28503 / 5000000, 9501 / 1250000, 3167 / 312500, 67563 / 5000000],
        B' := 12769 / 20,
        cert := { m := 1276, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 13), .pdd (133 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 14), .pdd (66 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 11), .pdd (73 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 12), .pdd (71 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (174 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 9), .pdd (103) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 10), .pdd (949 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (909 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (441 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((11, 4), .pdd (139000) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 5), .pdd (48200) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (26800) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (18600) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 2359700000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000],
        ds := [2249 / 10000000, 9651 / 10000000, 1687 / 1250000, 3599 / 2000000, 11997 / 5000000, 31993 / 10000000, 21329 / 5000000, 28439 / 5000000, 37919 / 5000000, 50559 / 5000000, 5393 / 400000],
        B' := 15694 / 25,
        cert := { m := 1255, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (503 / 100) { m := 1276, r := 9 / 10, t := 2 } 639 1 55 100),
        ((1, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 12), .pdd (72 / 5) { m := 1276, r := 0, t := 1 } 639 0 0 1),
        ((2, 13), .pdd (141 / 10) { m := 1276, r := 0, t := 1 } 639 0 0 1),
        ((2, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 719200000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000],
        ds := [1531 / 5000000, 8839 / 10000000, 1687 / 1250000, 3599 / 2000000, 11997 / 5000000, 31993 / 10000000, 21329 / 5000000, 28439 / 5000000, 37919 / 5000000, 50559 / 5000000, 5393 / 400000],
        B' := 62577 / 100,
        cert := { m := 1251, r := 27 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (29 / 10) { m := 1255, r := 0, t := 1 } 628 0 0 1),
        ((1, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1252, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_G_m3_i0_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid3_eighteen_W_G (some B_mid2_eighteen_W_G) caps_18_w9_1 chain_18_G_m3_i0_r6 = true := by
  decide +kernel

def chain_18_G_m3_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 804220488 / 145,
  Dcell := 1241081,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000],
    B' := 73859 / 100,
    cert := { m := 1477, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 126710000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 4 / 125, 41 / 1000, 51 / 1000, 113 / 2000, 127 / 2000, 39 / 500],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 111513 / 100000000, 29737 / 20000000, 198247 / 100000000, 26433 / 10000000, 352441 / 100000000, 234961 / 50000000, 820617 / 100000000],
        B' := 34433 / 50,
        cert := { m := 1377, r := 8 / 25, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (61 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 12), .pdd (219 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (251 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((5, 10), .pdd (161 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (77 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (451 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .pdd (517 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (289 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (356 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (426 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (498 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (929 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (119) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (146) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (175) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (179) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (233) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (298) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (367) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (408) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (530) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (678) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (500) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (640) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (832) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 493700000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 21 / 2000, 11 / 500, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000],
        ds := [3419 / 100000000, 10169 / 25000000, 141537 / 100000000, 47179 / 25000000, 125811 / 50000000, 335497 / 100000000, 44733 / 10000000, 14911 / 2500000, 397627 / 50000000, 1060339 / 100000000],
        B' := 63793 / 100,
        cert := { m := 1275, r := 43 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (111 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 15), .pdd (23 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 11), .pdd (227 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 12), .pdd (116 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (119 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 10), .pdd (493 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (503 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (103 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (529 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((5, 8), .pdd (107) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (107) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (109) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (111) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (114) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((6, 7), .pdd (251) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (239) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (240) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (243) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (248) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (254) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (527) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (502) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (504) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (511) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (522) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 6), .pdd (1240) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (1050) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (1000) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (1000) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (1020) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 5), .pdd (3190) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (2340) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (1980) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (1880) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (1890) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 5), .pdd (5590) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (4100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (3460) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (3300) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 1759200000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000],
        ds := [1531 / 5000000, 8839 / 10000000, 111 / 80000, 37 / 20000, 24667 / 10000000, 3289 / 1000000, 21927 / 5000000, 58473 / 10000000, 19491 / 2500000, 6497 / 625000],
        B' := 15316 / 25,
        cert := { m := 1225, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (121 / 25) { m := 1275, r := 4 / 5, t := 2 } 638 0 0 1),
        ((1, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 12), .pdd (147 / 10) { m := 1275, r := 0, t := 1 } 638 0 0 1),
        ((2, 13), .pdd (72 / 5) { m := 1275, r := 0, t := 1 } 638 0 0 1),
        ((2, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 11), .pdd (401 / 10) { m := 1275, r := 0, t := 1 } 638 0 0 1),
        ((3, 12), .pdd (194 / 5) { m := 1275, r := 0, t := 1 } 638 0 0 1),
        ((3, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 9), .pdd (112) { m := 1275, r := 0, t := 1 } 638 0 0 1),
        ((4, 10), .pdd (104) { m := 1275, r := 0, t := 1 } 638 0 0 1),
        ((4, 11), .pdd (997 / 10) { m := 1275, r := 0, t := 1 } 638 0 0 1),
        ((4, 12), .pdd (482 / 5) { m := 1275, r := 0, t := 1 } 638 0 0 1),
        ((4, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_G_m3_i0_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid3_eighteen_W_G (some B_mid2_eighteen_W_G) caps_18_w9_1 chain_18_G_m3_i0_r7 = true := by
  decide +kernel

def chain_18_G_m3_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 352035914400 / 2281,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000],
    B' := 72029 / 100,
    cert := { m := 1440, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 13046000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 27 / 1000, 7 / 200, 23 / 500, 13 / 250, 127 / 2000, 153 / 2000],
        ds := [3419 / 100000000, 6739 / 50000000, 9869 / 10000000, 4657 / 3125000, 198699 / 100000000, 264933 / 100000000, 88311 / 25000000, 265623 / 50000000, 727927 / 100000000],
        B' := 65047 / 100,
        cert := { m := 1300, r := 47 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 13), .pdd (14) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .pdd (76 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 11), .pdd (129 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (143 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (157 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((5, 9), .pdd (244 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (278 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (125 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (346 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((6, 8), .pdd (171 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (496 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (113) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (127) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (141) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (181) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (214) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (248) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (282) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (317) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (342) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (405) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (470) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (535) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (500) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (601) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (711) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (825) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 5573700000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200],
        ds := [1439 / 10000000, 10461 / 10000000, 7113 / 5000000, 18969 / 10000000, 6323 / 2500000, 33723 / 10000000, 11241 / 2500000, 3747 / 625000, 79937 / 10000000],
        B' := 30259 / 50,
        cert := { m := 1210, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 12), .pdd (239 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 13), .pdd (112 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 14), .pdd (213 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 11), .pdd (343 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 12), .pdd (316 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (296 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 9), .pdd (218) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 10), .pdd (190) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (171) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (157) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((5, 8), .pdd (617) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (509) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (442) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (398) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (366) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((6, 7), .pdd (1800) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (1370) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (1140) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (986) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (886) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (816) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (3780) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (2890) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (2390) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (2070) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (1860) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 6), .pdd (11200) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (7530) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (5760) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (4760) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (4130) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 5), .pdd (41300) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (21100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (14200) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (10800) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (8940) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m3_i0_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid3_eighteen_W_G (some B_mid2_eighteen_W_G) caps_18_w9_1 chain_18_G_m3_i0_r8 = true := by
  decide +kernel

def chain_18_G_m3_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 9974350821600 / 2977,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000],
    B' := 17401 / 25,
    cert := { m := 1392, r := 2 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 690600000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 19 / 2000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000],
        ds := [3419 / 100000000, 8169 / 25000000, 29757 / 20000000, 101697 / 50000000, 33899 / 12500000, 36159 / 10000000, 482121 / 100000000, 160707 / 25000000],
        B' := 15232 / 25,
        cert := { m := 1218, r := 14 / 25, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (113 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 12), .pdd (213 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (221 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .pdd (229 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 10), .pdd (433 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (447 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (231 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (479 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((5, 8), .pdd (911 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (93) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (479 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (99) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (102) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((6, 7), .pdd (202) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (203) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (207) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (213) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (221) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (228) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (424) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (427) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (436) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (449) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (464) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 6), .pdd (874) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (846) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (850) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (869) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (894) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m3_i0_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid3_eighteen_W_G (some B_mid2_eighteen_W_G) caps_18_w9_1 chain_18_G_m3_i0_r9 = true := by
  decide +kernel

def chain_18_G_m3_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 142306780409280 / 127,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000],
    B' := 34641 / 50,
    cert := { m := 1385, r := 16 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 51484000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 2 / 125, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16],
        ds := [639 / 10000000, 9599 / 10000000, 15141 / 10000000, 5047 / 2500000, 13459 / 5000000, 35891 / 10000000, 9571 / 2000000],
        B' := 15024 / 25,
        cert := { m := 1201, r := 23 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 13), .pdd (68 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 14), .pdd (67 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 11), .pdd (71 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 12), .pdd (69 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (34) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 9), .pdd (977 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 10), .pdd (92) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (883 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (859 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((5, 8), .pdd (249) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (228) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (214) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (206) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (200) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((6, 7), .pdd (638) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (556) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (508) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (478) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (459) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (446) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (1340) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (1170) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (1070) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (1000) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (964) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_m3_i0_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid3_eighteen_W_G (some B_mid2_eighteen_W_G) caps_18_w9_1 chain_18_G_m3_i0_r10 = true := by
  decide +kernel

def chain_18_G_m3_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 88832755229384736 / 25,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000],
    B' := 7063 / 10,
    cert := { m := 1412, r := 3 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 151050000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400],
        ds := [3419 / 100000000, 64173 / 100000000, 159653 / 100000000, 212871 / 100000000, 283829 / 100000000, 378439 / 100000000],
        B' := 31639 / 50,
        cert := { m := 1265, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (121 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 15), .pdd (61 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 11), .pdd (129 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 12), .pdd (129 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (259 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 9), .pdd (661 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 10), .pdd (647 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (321 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (641 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((5, 8), .pdd (161) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (154) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (151) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (150) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (150) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((6, 7), .pdd (387) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (358) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (344) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (336) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (333) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (333) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 42790000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400],
        ds := [1531 / 5000000, 8839 / 10000000, 7309 / 5000000, 20363 / 10000000, 27151 / 10000000, 18101 / 5000000],
        B' := 15304 / 25,
        cert := { m := 1224, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1252, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 12), .pdd (45 / 2) { m := 1265, r := 0, t := 1 } 633 0 0 1),
        ((2, 13), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1252, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1252, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_G_m3_i0_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_mid3_eighteen_W_G (some B_mid2_eighteen_W_G) caps_18_w9_1 chain_18_G_m3_i0_r11 = true := by
  decide +kernel

private def Wlo_18_G_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_18_G_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 9

private def capsOf_18_G_m3 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_18_w9_1

private def chainOf_18_G_m3 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_18_G_m3_i0_r5
  | _, 1 => chain_18_G_m3_i0_r6
  | _, 2 => chain_18_G_m3_i0_r7
  | _, 3 => chain_18_G_m3_i0_r8
  | _, 4 => chain_18_G_m3_i0_r9
  | _, 5 => chain_18_G_m3_i0_r10
  | _, _ => chain_18_G_m3_i0_r11

private def ivList_18_G_m3 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_eighteen_W_G_m3
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetI)
    (hprime_divs : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_eighteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 18 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid3_eighteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_eighteen_W_G primes_eighteen_W_G
    620 16 556 10000 modulus_eighteen_W_G primes_eighteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_eighteen_W_G.toFinset, q) = NQ_eighteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_eighteen_W_G_eq.symm)
  have hdvd : 232792560 * NQ_eighteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_18_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 18) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_eighteen_W_G) (Q := primes_eighteen_W_G.toFinset) (facs := facsBase18)
    (tab := GcdShiftGen.dmaxTable 18) (Mn := StagedCells.sharpM_18)
    (B_mid := B_mid3_eighteen_W_G) (B_prior := (some B_mid2_eighteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_18_ok hdvd GcdShiftGen.checkDmaxTable_18_ok sharpM_18_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_eighteen_W_G_m2 hprev hgenum hprime_divs v hv hprim)
    ivList_18_G_m3 Wlo_18_G_m3 Whi_18_G_m3 capsOf_18_G_m3 (fun _ => Fin 7) chainOf_18_G_m3
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_18_G_m3], by norm_num [Wlo_18_G_m3]; linarith, by norm_num [Whi_18_G_m3]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_18 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_18_zero_4 a hra ha_le; omega
      · have hrow : effCapG_18 5 a ≤ 1199 := effCapG_18_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_18_G_m3 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m3 iv ⟨0, by omega⟩).Dcell = 1199 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 6 a ≤ 73005 := effCapG_18_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_18_G_m3 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m3 iv ⟨1, by omega⟩).Dcell = 73005 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 7 a ≤ 1241081 := effCapG_18_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_18_G_m3 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m3 iv ⟨2, by omega⟩).Dcell = 1241081 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 8 a ≤ 27163265 := effCapG_18_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_18_G_m3 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m3 iv ⟨3, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 9 a ≤ 461775501 := effCapG_18_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_18_G_m3 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m3 iv ⟨4, by omega⟩).Dcell = 461775501 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 10 a ≤ 16470692177 := effCapG_18_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_18_G_m3 iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m3 iv ⟨5, by omega⟩).Dcell = 16470692177 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 11 a ≤ 34271896307633 := effCapG_18_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_18_G_m3 iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_18_G_m3 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_18_G_m3 iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_18_G_m3 iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_18_G_m3 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_18_G_m3_i0_r5 from rfl]; dsimp only [chain_18_G_m3_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (4627 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m3 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_18_G_m3_i0_r6 from rfl]; dsimp only [chain_18_G_m3_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (3671 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m3 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_18_G_m3_i0_r7 from rfl]; dsimp only [chain_18_G_m3_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (290) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m3 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_18_G_m3_i0_r8 from rfl]; dsimp only [chain_18_G_m3_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m3 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_18_G_m3_i0_r9 from rfl]; dsimp only [chain_18_G_m3_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m3 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_18_G_m3_i0_r10 from rfl]; dsimp only [chain_18_G_m3_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (381 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_18_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G_m3 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_18_G_m3_i0_r11 from rfl]; dsimp only [chain_18_G_m3_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (25 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_18_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_18_w9_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_G_m3, caps_18_w9_1] using hRle) (by simpa [capsOf_18_G_m3, caps_18_w9_1] using hcap_ne) s hs
      simpa [Whi_18_G_m3] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_18_G_m3_i0_r5_ok
      · exact chain_18_G_m3_i0_r6_ok
      · exact chain_18_G_m3_i0_r7_ok
      · exact chain_18_G_m3_i0_r8_ok
      · exact chain_18_G_m3_i0_r9_ok
      · exact chain_18_G_m3_i0_r10_ok
      · exact chain_18_G_m3_i0_r11_ok

def caps_18_w21_8_pairs : List (ℕ × ℕ) :=
  [(7, 800), (69, 4000), (103, 4000), (69, 2000), (7, 160), (217, 4000), (131, 2000), (311, 4000), (91, 1000), (211, 2000), (61, 500), (563, 4000), (13, 80), (189, 1000), (89, 400), (1073, 4000), (0, 1)]
def caps_18_w21_8 : List ℚ := ratCapsToList caps_18_w21_8_pairs
theorem caps_18_w21_8_ok : checkRatCapsNat 18 128 21 8 caps_18_w21_8_pairs = true := by
  decide +kernel

def chain_18_G_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 15539040 / 4627,
  Dcell := 1199,
  W_lo := 1 / 2,
  W_hi := 21 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 18908 / 25,
    cert := { m := 1512, r := 16 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1450300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 304, 17 / 1000, 27 / 1000, 67 / 2000, 21 / 500, 51 / 1000, 127 / 2000, 131 / 2000, 161 / 2000, 12 / 133],
        ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 38319 / 50000000, 115497 / 100000000, 38499 / 25000000, 205329 / 100000000, 273773 / 100000000, 365031 / 100000000, 121677 / 25000000, 330001 / 50000000, 880003 / 100000000],
        B' := 14727 / 20,
        cert := { m := 1472, r := 7 / 10, t := 4 }
      },
      closures := [
        ((4, 13), .pdd (359 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .pdd (481 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (173 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (511 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (179 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (361 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (117 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (87 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (64 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (431 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (391 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (127 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (94 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (447 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (81 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (263 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (179 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (153 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (277 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (153 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (207 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (221 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (56 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (152 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 157640000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 33 / 500, 161 / 2000, 161 / 2000, 207 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 169263 / 10000000],
        B' := 35839 / 50,
        cert := { m := 1433, r := 14 / 25, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (49 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .pdd (153 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (33 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (221 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .pdd (57 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (33 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (23 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (129 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (863 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (257 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (769 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (107 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (15) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (321 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (53 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (79 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (221 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (123 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (58 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (191 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (143 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (751 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (86 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (162 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (267 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (119 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (273 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (257 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 5), .pdd (617 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 6), .pdd (383 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 17921000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 27 / 1000, 39 / 1000, 51 / 1000, 63 / 1000, 33 / 500, 161 / 2000, 17 / 200, 13 / 125, 13 / 125],
        ds := [3419 / 100000000, 6739 / 50000000, 5357 / 6250000, 114283 / 100000000, 76189 / 50000000, 203171 / 100000000, 54179 / 20000000, 180597 / 50000000, 60199 / 12500000, 642123 / 100000000, 214041 / 25000000, 71347 / 6250000],
        B' := 140079 / 200,
        cert := { m := 1400, r := 79 / 100, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (21 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (243 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (301 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 11), .pdd (16 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (17 / 4) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (109 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 9), .pdd (88 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (122 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (641 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (213 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (109 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (116 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (139 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (193 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (127 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (84 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (27 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (9) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (27 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (187 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (123 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (151 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (147 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (49 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (367 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (509 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (63 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (49 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (204 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (306 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (25 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (154 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (601 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (17) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (42) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (409 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 5), .pdd (238 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 6), .pdd (118) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 2901400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 41 / 2000, 33 / 1000, 21 / 500, 217 / 4000, 127 / 2000, 311 / 4000, 7 / 80, 13 / 125, 13 / 125, 243 / 2000],
        ds := [3419 / 100000000, 28977 / 100000000, 58091 / 50000000, 15491 / 10000000, 206547 / 100000000, 275397 / 100000000, 367197 / 100000000, 489597 / 100000000, 652797 / 100000000, 870397 / 100000000, 116053 / 10000000, 789171 / 50000000],
        B' := 13319 / 20,
        cert := { m := 1331, r := 9 / 10, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (207 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 12), .pdd (251 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (31 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (373 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 10), .pdd (327 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (407 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (259 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (639 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (423 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (146 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (761 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (237 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (121 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (111 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (167 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (58 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (15) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (187 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (119 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (12) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (181 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (163 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (203 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (62 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (211 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (317 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (439 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (571 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 5), .pdd (308 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (126 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (214 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (643 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (89) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (97 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (198 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (673 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (101) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 4), .pdd (711 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 5), .pdd (78) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 6), .pdd (159) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 63180000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 103 / 4000, 69 / 2000, 7 / 160, 217 / 4000, 131 / 2000, 311 / 4000, 91 / 1000, 211 / 2000, 61 / 500, 563 / 4000],
        ds := [3599 / 100000000, 27997 / 25000000, 14961 / 10000000, 207231 / 100000000, 69077 / 25000000, 368411 / 100000000, 98243 / 20000000, 327477 / 50000000, 873273 / 100000000, 291091 / 25000000, 776243 / 50000000, 1034991 / 50000000],
        B' := 125531 / 200,
        cert := { m := 1255, r := 31 / 100, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 13), .pdd (59 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .pdd (133 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (74 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (116 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (27 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (617 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (9) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (51 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (57 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (133 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (89 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (104 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (237 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (132 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (307 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((7, 6), .pdd (489 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (312 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (378 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (177 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (101) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (112) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 5), .pdd (121) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (166) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (211) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (257) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (300) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 4), .pdd (137) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (205) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (281) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (358) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (434) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 4), .pdd (215) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (322) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (440) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (562) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 3), .pdd (154) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 4), .pdd (312) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 5), .pdd (468) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 6), .pdd (640) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 896630000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 69 / 2000, 7 / 160, 217 / 4000, 131 / 2000, 311 / 4000, 91 / 1000, 211 / 2000, 61 / 500, 563 / 4000],
        ds := [1531 / 5000000, 8839 / 10000000, 7309 / 5000000, 10361 / 5000000, 2763 / 1000000, 921 / 250000, 49121 / 10000000, 13099 / 2000000, 87327 / 10000000, 29109 / 2500000, 9703 / 625000, 103499 / 5000000],
        B' := 24429 / 40,
        cert := { m := 1221, r := 9 / 20, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (247 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((1, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 12), .pdd (156 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 13), .pdd (131 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_G_i0_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w21_8 chain_18_G_i0_r5 = true := by
  decide +kernel

def chain_18_G_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 946144800 / 3671,
  Dcell := 73005,
  W_lo := 1 / 2,
  W_hi := 21 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000],
    B' := 151057 / 200,
    cert := { m := 1510, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1025500000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 304, 9 / 500, 27 / 1000, 67 / 2000, 83 / 2000, 51 / 1000, 127 / 2000, 13 / 200, 161 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 84769 / 100000000, 56513 / 50000000, 75351 / 50000000, 200937 / 100000000, 267917 / 100000000, 357223 / 100000000, 238149 / 50000000, 902009 / 100000000],
        B' := 146053 / 200,
        cert := { m := 1460, r := 53 / 100, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (257 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (357 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .pdd (119 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (377 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (111 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (771 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (88 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (6) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (947 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (139 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (431 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (157 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (67 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (211 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (217 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (79 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (269 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (173 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (74 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (27) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (151 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (103 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (44) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (54 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (293 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 63614000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 23 / 1000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 143 / 2000, 161 / 2000, 171 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 105917 / 100000000, 141223 / 100000000, 94149 / 50000000, 50213 / 20000000, 167377 / 50000000, 446339 / 100000000, 595119 / 100000000, 198373 / 25000000],
        B' := 17756 / 25,
        cert := { m := 1420, r := 12 / 25, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (149 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 11), .pdd (11 / 4) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (189 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (497 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 10), .pdd (101 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (589 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (81 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (53 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (609 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (471 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (137 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (189 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (777 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (25 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (97 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (283 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (383 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (14) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (113 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (35) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (753 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (83 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (61 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (246 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (77 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (34) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (623 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (62 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (184 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (813 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 6873400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 27 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 73 / 1000, 161 / 2000, 187 / 2000, 13 / 125],
        ds := [3419 / 100000000, 6739 / 50000000, 9869 / 10000000, 78067 / 50000000, 208179 / 100000000, 277573 / 100000000, 185049 / 50000000, 98693 / 20000000, 328977 / 50000000, 109659 / 12500000, 36553 / 3125000],
        B' := 135093 / 200,
        cert := { m := 1350, r := 93 / 100, t := 6 }
      },
      closures := [
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 13), .pdd (303 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (371 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 11), .pdd (83 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (541 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (681 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 9), .pdd (389 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (557 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (761 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (993 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (25 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (573 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (839 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (12) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (82 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (107 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (337 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (109 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (16) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (114 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (156 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (377 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (141 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (114 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (167 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (239 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (167 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (156 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (252 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (369 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (25 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (293 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (274 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (443 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (119 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (278 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (104) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 144310000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 1000, 103 / 4000, 69 / 2000, 7 / 160, 217 / 4000, 131 / 2000, 311 / 4000, 91 / 1000, 211 / 2000, 61 / 500],
        ds := [3419 / 100000000, 64173 / 100000000, 79629 / 50000000, 26543 / 12500000, 141563 / 50000000, 188751 / 50000000, 503337 / 100000000, 167779 / 25000000, 447411 / 50000000, 1193097 / 100000000, 1590797 / 100000000],
        B' := 25399 / 40,
        cert := { m := 1269, r := 19 / 20, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (66 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (149 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (181 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (43 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (143 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (581 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (727 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (89 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (53 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (123 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (109 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (67 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (84 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (41 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (122 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (177 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (231 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (57 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (178 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (218 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (519 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 6), .pdd (127 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (178 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (463 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (286 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (143 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (438 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (48) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (673 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (175 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (108) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (135) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 5), .pdd (553 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (861 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (121) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (157) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (194) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 4), .pdd (256 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (468 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (146) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (204) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (266) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 4), .pdd (402 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (147) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (229) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (320) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 1604700000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 69 / 2000, 7 / 160, 217 / 4000, 131 / 2000, 311 / 4000, 91 / 1000, 211 / 2000, 61 / 500],
        ds := [1531 / 5000000, 8839 / 10000000, 7309 / 5000000, 4217 / 2000000, 14061 / 5000000, 37497 / 10000000, 49997 / 10000000, 66663 / 10000000, 22221 / 2500000, 7407 / 625000, 2469 / 156250],
        B' := 30681 / 50,
        cert := { m := 1227, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (217 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((1, 16), .pdd (57 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 12), .pdd (531 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 13), .pdd (141 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .pdd (149 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_G_i0_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w21_8 chain_18_G_i0_r6 = true := by
  decide +kernel

def chain_18_G_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 804220488 / 145,
  Dcell := 1241081,
  W_lo := 1 / 2,
  W_hi := 21 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000],
    B' := 73859 / 100,
    cert := { m := 1477, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 126710000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 3 / 50, 127 / 2000, 161 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 111513 / 100000000, 29737 / 20000000, 198247 / 100000000, 26433 / 10000000, 352441 / 100000000, 234961 / 50000000, 489551 / 50000000],
        B' := 68707 / 100,
        cert := { m := 1374, r := 7 / 50, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (253 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .pdd (79 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (343 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (229 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .pdd (589 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (321 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (239 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (669 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (893 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (463 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (749 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (56 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (78 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (132 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (477 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (77 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (23) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (136 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (56 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (101 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (163 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (147 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (301 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (272 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (429 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (103 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (423 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 413780000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 3 / 250, 49 / 2000, 69 / 2000, 7 / 160, 217 / 4000, 131 / 2000, 311 / 4000, 91 / 1000, 13 / 125],
        ds := [3419 / 100000000, 27087 / 50000000, 31657 / 20000000, 211047 / 100000000, 281397 / 100000000, 93799 / 25000000, 250131 / 50000000, 83377 / 12500000, 177871 / 20000000, 1185807 / 100000000],
        B' := 125459 / 200,
        cert := { m := 1254, r := 59 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (109 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (5 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (279 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (17 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (101 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (471 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (389 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (103 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (651 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (159 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (189 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (639 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (899 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (119 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (15) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (92 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (228 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (68 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (191 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (126 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (319 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (39) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 6), .pdd (117 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (183 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (136 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (383 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (507 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (64) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (221 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (173 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (103 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (145 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (959 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 5), .pdd (109 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (397 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (621 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (923 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (130) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (194 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (707 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (111) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (164) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 539880000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 69 / 2000, 7 / 160, 217 / 4000, 131 / 2000, 311 / 4000, 91 / 1000, 211 / 2000],
        ds := [1531 / 5000000, 8839 / 10000000, 7309 / 5000000, 4217 / 2000000, 28691 / 10000000, 7651 / 2000000, 51007 / 10000000, 6801 / 1000000, 90681 / 10000000, 120909 / 10000000],
        B' := 60283 / 100,
        cert := { m := 1205, r := 33 / 50, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (27 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((1, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 12), .pdd (699 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 13), .pdd (363 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (177 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (92 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((10, 4), .pdd (3000) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (2420) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (2200) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (2090) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (2140) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_i0_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w21_8 chain_18_G_i0_r7 = true := by
  decide +kernel

def chain_18_G_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 352035914400 / 2281,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 21 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000],
    B' := 72029 / 100,
    cert := { m := 1440, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 13046000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 27 / 1000, 37 / 1000, 49 / 1000, 7 / 125, 127 / 2000, 161 / 2000],
        ds := [3419 / 100000000, 6739 / 50000000, 9869 / 10000000, 155273 / 100000000, 207031 / 100000000, 138021 / 50000000, 368057 / 100000000, 490743 / 100000000, 489551 / 50000000],
        B' := 64703 / 100,
        cert := { m := 1294, r := 3 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (219 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (51 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (63 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 11), .pdd (169 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (112 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (143 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 9), .pdd (71 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (531 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (371 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (197 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (63 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (17 / 4) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (697 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (52 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (29 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (193 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (271 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (101 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (83 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (124 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (173 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (123 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (23) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (377 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (563 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (163 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (92 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (172 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (282 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 3806200000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 69 / 4000, 103 / 4000, 69 / 2000, 7 / 160, 217 / 4000, 131 / 2000, 311 / 4000, 91 / 1000],
        ds := [1689 / 10000000, 10211 / 10000000, 7309 / 5000000, 4217 / 2000000, 28949 / 10000000, 4911 / 1250000, 1637 / 312500, 34923 / 5000000, 93129 / 10000000],
        B' := 119209 / 200,
        cert := { m := 1192, r := 9 / 100, t := 2 }
      },
      closures := [
        ((1, 16), .pdd (21 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 12), .pdd (83 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 13), .pdd (449 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .pdd (241 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (109 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (59 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (99 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (223 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (247 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (269 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (399 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (229 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (103 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (569 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (311 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (717 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (423 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (486 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (109) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (121) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (132) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 6), .pdd (117) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (144) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (170) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (195) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (219) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (243) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (222) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (272) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (321) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (369) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (415) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 5), .pdd (321) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (398) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (488) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (576) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (662) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_i0_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w21_8 chain_18_G_i0_r8 = true := by
  decide +kernel

def chain_18_G_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 9974350821600 / 2977,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 21 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000],
    B' := 17401 / 25,
    cert := { m := 1392, r := 2 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 690600000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 1 / 100, 43 / 2000, 33 / 1000, 7 / 160, 217 / 4000, 131 / 2000, 311 / 4000],
        ds := [3419 / 100000000, 1143 / 3125000, 28977 / 20000000, 11579 / 5000000, 154387 / 50000000, 411699 / 100000000, 548933 / 100000000, 731911 / 100000000],
        B' := 120533 / 200,
        cert := { m := 1205, r := 33 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (217 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (251 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 12), .pdd (167 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (201 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (473 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 10), .pdd (91 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (117 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (29 / 4) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (218 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (507 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (183 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (247 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (127 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (157 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (339 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (54 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (31 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (21) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (27) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (167 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 6), .pdd (749 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (68 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (108 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (156 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (421 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (541 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (71 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (257 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (204 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (59) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (398 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_i0_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w21_8 chain_18_G_i0_r9 = true := by
  decide +kernel

def chain_18_G_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 142306780409280 / 127,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 21 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000],
    B' := 34641 / 50,
    cert := { m := 1385, r := 16 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 51484000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 103 / 4000, 69 / 2000, 7 / 160, 217 / 4000, 131 / 2000],
        ds := [3599 / 100000000, 27997 / 25000000, 14961 / 10000000, 210853 / 100000000, 36187 / 12500000, 81461 / 20000000, 271537 / 50000000],
        B' := 15038 / 25,
        cert := { m := 1203, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 13), .pdd (237 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .pdd (133 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (74 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (93 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (541 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (619 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (194 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (479 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (57 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (133 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (139 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (179 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (221 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (132 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (154 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (107 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (147 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (38) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (469 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (561 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (653 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 6), .pdd (287 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (43) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (591 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (763 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (471 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (113) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_i0_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w21_8 chain_18_G_i0_r10 = true := by
  decide +kernel

def chain_18_G_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 88832755229384736 / 25,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 21 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000],
    B' := 141259 / 200,
    cert := { m := 1412, r := 59 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 151050000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 1000, 103 / 4000, 69 / 2000, 7 / 160, 217 / 4000],
        ds := [3419 / 100000000, 64173 / 100000000, 42443 / 25000000, 226363 / 100000000, 150909 / 50000000, 205779 / 50000000],
        B' := 15759 / 25,
        cert := { m := 1260, r := 18 / 25, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (5 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (283 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (169 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (101 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (118 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (271 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (21 / 4) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (337 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (831 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (199 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (58 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (447 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (121 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (78 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (96 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (23) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (13) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (19) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (257 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (33) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (407 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (487 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 32722000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 69 / 2000, 7 / 160, 217 / 4000],
        ds := [1531 / 5000000, 8839 / 10000000, 7309 / 5000000, 4217 / 2000000, 28949 / 10000000, 8231 / 2000000],
        B' := 61011 / 100,
        cert := { m := 1220, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 12), .pdd (68 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 13), .pdd (67 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_G_i0_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w21_8 chain_18_G_i0_r11 = true := by
  decide +kernel

def caps_18_w19_4_pairs : List (ℕ × ℕ) :=
  [(7, 800), (69, 4000), (103, 4000), (137, 4000), (173, 4000), (21, 400), (1, 16), (37, 500), (173, 2000), (201, 2000), (93, 800), (67, 500), (621, 4000), (723, 4000), (427, 2000), (207, 800), (0, 1)]
def caps_18_w19_4 : List ℚ := ratCapsToList caps_18_w19_4_pairs
theorem caps_18_w19_4_ok : checkRatCapsNat 18 128 19 4 caps_18_w19_4_pairs = true := by
  decide +kernel

def chain_18_G_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 155390400 / 72539,
  Dcell := 1199,
  W_lo := 21 / 8,
  W_hi := 19 / 4,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 30091 / 40,
    cert := { m := 1504, r := 11 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 1450300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 304, 17 / 1000, 27 / 1000, 67 / 2000, 21 / 500, 51 / 1000, 127 / 2000, 131 / 2000, 161 / 2000, 12 / 133],
        ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 38319 / 50000000, 115497 / 100000000, 38499 / 25000000, 205329 / 100000000, 273773 / 100000000, 365031 / 100000000, 121677 / 25000000, 330001 / 50000000, 880003 / 100000000],
        B' := 7323 / 10,
        cert := { m := 1464, r := 3 / 5, t := 6 }
      },
      closures := [
        ((4, 13), .pdd (359 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .pdd (481 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (173 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (511 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (179 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (361 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (117 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (87 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (64 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (431 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (391 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (127 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (94 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (447 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (81 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (263 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (179 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (153 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (277 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (153 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (207 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (221 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (56 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (152 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 157640000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 33 / 500, 161 / 2000, 161 / 2000, 207 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 169263 / 10000000],
        B' := 142547 / 200,
        cert := { m := 1425, r := 47 / 100, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (49 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .pdd (153 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (33 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (221 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .pdd (57 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (33 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (23 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (129 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (863 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (257 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (769 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (107 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (15) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (321 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (53 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (79 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (221 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (123 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (58 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (191 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (143 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (751 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (86 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (162 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (267 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (119 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (273 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (257 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 5), .pdd (617 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 6), .pdd (383 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 17921000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 27 / 1000, 39 / 1000, 51 / 1000, 1 / 16, 33 / 500, 161 / 2000, 17 / 200, 13 / 125, 13 / 125],
        ds := [3419 / 100000000, 6739 / 50000000, 5357 / 6250000, 114283 / 100000000, 76189 / 50000000, 203171 / 100000000, 54179 / 20000000, 180597 / 50000000, 60199 / 12500000, 642123 / 100000000, 214041 / 25000000, 71347 / 6250000],
        B' := 139269 / 200,
        cert := { m := 1392, r := 69 / 100, t := 6 }
      },
      closures := [
        ((2, 16), .pdd (21 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (243 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (301 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 11), .pdd (16 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (17 / 4) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (109 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 9), .pdd (88 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (122 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (641 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (213 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (109 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (116 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (139 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (193 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (127 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (84 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (551 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (459 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (69 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (191 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (151 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (147 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (49 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (367 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (509 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (63 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (49 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (204 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (306 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (25 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (154 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (601 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (17) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (42) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (409 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 5), .pdd (238 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 6), .pdd (118) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 2901400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 41 / 2000, 33 / 1000, 21 / 500, 21 / 400, 1 / 16, 37 / 500, 173 / 2000, 201 / 2000, 13 / 125, 243 / 2000],
        ds := [3419 / 100000000, 28977 / 100000000, 58091 / 50000000, 15491 / 10000000, 206547 / 100000000, 275397 / 100000000, 367197 / 100000000, 489597 / 100000000, 652797 / 100000000, 870397 / 100000000, 116053 / 10000000, 789171 / 50000000],
        B' := 132381 / 200,
        cert := { m := 1323, r := 81 / 100, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (207 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 12), .pdd (251 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (31 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (373 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 10), .pdd (327 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (407 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (259 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (639 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (423 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (146 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (761 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (237 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (121 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (119 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (179 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (62 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (161 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (201 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (51 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (71 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (121 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (182 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (252 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (328 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 5), .pdd (64 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (261 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (443 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (667 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (923 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (109 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (223 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (379 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (114) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 4), .pdd (711 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 5), .pdd (78) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 6), .pdd (159) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 63180000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 37 / 500, 173 / 2000, 201 / 2000, 93 / 800, 67 / 500],
        ds := [3599 / 100000000, 10551 / 10000000, 140681 / 100000000, 7503 / 4000000, 250101 / 100000000, 333469 / 100000000, 222313 / 50000000, 118567 / 20000000, 790447 / 100000000, 105393 / 10000000, 35131 / 2500000, 936827 / 50000000],
        B' := 63277 / 100,
        cert := { m := 1265, r := 27 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 13), .pdd (59 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .pdd (133 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (74 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (116 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (27 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (617 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (909 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (52 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (58 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (67 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (181 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (106 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (241 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (269 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (313 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((11, 4), .pdd (259) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (388) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (530) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (676) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 4), .pdd (384) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 5), .pdd (576) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 6), .pdd (787) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 2481500000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 37 / 500, 173 / 2000, 201 / 2000, 93 / 800, 67 / 500],
        ds := [2559 / 10000000, 9341 / 10000000, 14047 / 10000000, 1873 / 1000000, 12487 / 5000000, 33299 / 10000000, 44399 / 10000000, 59199 / 10000000, 78933 / 10000000, 21049 / 2000000, 140327 / 10000000, 187103 / 10000000],
        B' := 30817 / 50,
        cert := { m := 1232, r := 17 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (103 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((1, 16), .pdd (109 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 12), .pdd (239 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 13), .pdd (128 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .pdd (109 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_G_i1_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w19_4 chain_18_G_i1_r5 = true := by
  decide +kernel

def chain_18_G_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 105127200 / 529,
  Dcell := 73005,
  W_lo := 21 / 8,
  W_hi := 19 / 4,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000],
    B' := 150589 / 200,
    cert := { m := 1505, r := 89 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 1025500000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 304, 9 / 500, 27 / 1000, 67 / 2000, 83 / 2000, 51 / 1000, 127 / 2000, 13 / 200, 161 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 84769 / 100000000, 56513 / 50000000, 75351 / 50000000, 200937 / 100000000, 267917 / 100000000, 357223 / 100000000, 238149 / 50000000, 902009 / 100000000],
        B' := 29117 / 40,
        cert := { m := 1455, r := 17 / 20, t := 6 }
      },
      closures := [
        ((4, 12), .pdd (257 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (357 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .pdd (119 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (377 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (111 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (771 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (88 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (6) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (947 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (139 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (431 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (157 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (67 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (211 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (217 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (79 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (269 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (173 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (74 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (27) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (151 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (103 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (44) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (54 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (293 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 63614000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 23 / 1000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 143 / 2000, 161 / 2000, 171 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 105917 / 100000000, 141223 / 100000000, 94149 / 50000000, 50213 / 20000000, 167377 / 50000000, 446339 / 100000000, 595119 / 100000000, 198373 / 25000000],
        B' := 7079 / 10,
        cert := { m := 1415, r := 4 / 5, t := 6 }
      },
      closures := [
        ((3, 14), .pdd (149 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 11), .pdd (11 / 4) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (189 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (497 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 10), .pdd (101 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (589 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (81 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (53 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (609 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (471 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (137 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (189 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (777 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (25 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (97 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (283 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (383 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (14) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (113 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (35) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (753 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (83 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (61 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (246 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (77 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (34) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (623 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (62 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (184 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (813 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 6873400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 27 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 73 / 1000, 161 / 2000, 187 / 2000, 13 / 125],
        ds := [3419 / 100000000, 6739 / 50000000, 9869 / 10000000, 78067 / 50000000, 208179 / 100000000, 277573 / 100000000, 185049 / 50000000, 98693 / 20000000, 328977 / 50000000, 109659 / 12500000, 36553 / 3125000],
        B' := 5385 / 8,
        cert := { m := 1346, r := 1 / 4, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 13), .pdd (303 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (371 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 11), .pdd (83 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (541 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (681 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 9), .pdd (389 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (557 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (761 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (993 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (25 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (573 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (839 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (12) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (82 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (107 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (701 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (113 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (83 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (237 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (65 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (377 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (141 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (114 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (167 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (239 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (167 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (156 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (252 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (369 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (25 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (293 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (274 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (443 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (119 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (278 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (104) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 144310000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 37 / 500, 173 / 2000, 201 / 2000, 93 / 800],
        ds := [3419 / 100000000, 64173 / 100000000, 144431 / 100000000, 7703 / 4000000, 256767 / 100000000, 342357 / 100000000, 456477 / 100000000, 608637 / 100000000, 202879 / 25000000, 541011 / 50000000, 1442697 / 100000000],
        B' := 12811 / 20,
        cert := { m := 1281, r := 1 / 10, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (66 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (149 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (181 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (43 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (143 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (587 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (367 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (899 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (107 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (62 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (111 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (137 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (171 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (21) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (249 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (19) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (247 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (61 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (381 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (467 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (278 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (276 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (773 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (101) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (124) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (155) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 5), .pdd (324 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (101) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (141) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (184) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (228) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (111) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (173) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (242) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (315) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 4), .pdd (484 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (177) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (275) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (386) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 3866700000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 37 / 500, 173 / 2000, 201 / 2000, 93 / 800],
        ds := [1689 / 10000000, 10211 / 10000000, 14303 / 10000000, 19071 / 10000000, 6357 / 2500000, 6781 / 2000000, 45207 / 10000000, 15069 / 2500000, 80369 / 10000000, 107159 / 10000000, 142879 / 10000000],
        B' := 31139 / 50,
        cert := { m := 1245, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (213 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 12), .pdd (421 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 13), .pdd (91 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .pdd (489 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 536840000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 37 / 500, 173 / 2000, 201 / 2000, 93 / 800],
        ds := [1531 / 5000000, 8839 / 10000000, 14303 / 10000000, 19071 / 10000000, 6357 / 2500000, 6781 / 2000000, 45207 / 10000000, 15069 / 2500000, 80369 / 10000000, 107159 / 10000000, 142879 / 10000000],
        B' := 24749 / 40,
        cert := { m := 1237, r := 9 / 20, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (109 / 50) { m := 1245, r := 0, t := 1 } 623 0 0 1),
        ((1, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_G_i1_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w19_4 chain_18_G_i1_r6 = true := by
  decide +kernel

def chain_18_G_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 1116972900 / 217,
  Dcell := 1241081,
  W_lo := 21 / 8,
  W_hi := 19 / 4,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000],
    B' := 147583 / 200,
    cert := { m := 1475, r := 83 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 126710000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 3 / 50, 127 / 2000, 161 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 111513 / 100000000, 29737 / 20000000, 198247 / 100000000, 26433 / 10000000, 352441 / 100000000, 234961 / 50000000, 489551 / 50000000],
        B' := 137279 / 200,
        cert := { m := 1372, r := 79 / 100, t := 6 }
      },
      closures := [
        ((3, 14), .pdd (253 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .pdd (79 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (343 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (229 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .pdd (589 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (321 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (239 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (669 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (893 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (463 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (749 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (56 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (78 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (132 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (477 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (77 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (23) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (136 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (56 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (101 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (163 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (147 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (301 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (272 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (429 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (103 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (423 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 413780000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 3 / 250, 49 / 2000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 37 / 500, 173 / 2000, 201 / 2000],
        ds := [3419 / 100000000, 27087 / 50000000, 147669 / 100000000, 196893 / 100000000, 65631 / 25000000, 21877 / 6250000, 46671 / 10000000, 622281 / 100000000, 207427 / 25000000, 553139 / 50000000],
        B' := 31581 / 50,
        cert := { m := 1263, r := 6 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (109 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (5 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (279 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (17 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (101 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (471 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (393 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (26 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (329 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (803 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (191 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (163 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (917 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (121 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (153 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (187 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (977 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (29 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (102 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (27) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (171 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (417 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (41 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (61 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (43) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (284 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (359 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (127 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (199 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (591 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (416 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (110) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 5), .pdd (128 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (233 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (364 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (108) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (152) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (219 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (398 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (125) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (185) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 940790000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 37 / 500, 173 / 2000, 201 / 2000],
        ds := [1531 / 5000000, 8839 / 10000000, 7269 / 5000000, 2423 / 1250000, 12923 / 5000000, 17231 / 5000000, 919 / 200000, 61267 / 10000000, 8169 / 1000000, 108921 / 10000000],
        B' := 121721 / 200,
        cert := { m := 1217, r := 21 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (241 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((1, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 12), .pdd (151 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 13), .pdd (127 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (151 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (16) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_G_i1_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w19_4 chain_18_G_i1_r7 = true := by
  decide +kernel

def chain_18_G_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 352035914400 / 2281,
  Dcell := 27163265,
  W_lo := 21 / 8,
  W_hi := 19 / 4,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000],
    B' := 72029 / 100,
    cert := { m := 1440, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 13046000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 27 / 1000, 37 / 1000, 49 / 1000, 7 / 125, 127 / 2000, 161 / 2000],
        ds := [3419 / 100000000, 6739 / 50000000, 9869 / 10000000, 155273 / 100000000, 207031 / 100000000, 138021 / 50000000, 368057 / 100000000, 490743 / 100000000, 489551 / 50000000],
        B' := 64703 / 100,
        cert := { m := 1294, r := 3 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (219 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (51 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (63 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 11), .pdd (169 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (112 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (143 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 9), .pdd (71 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (531 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (371 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (197 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (63 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (17 / 4) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (697 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (52 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (29 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (193 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (271 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (101 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (83 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (124 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (173 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (123 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (23) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (377 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (563 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (163 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (92 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (172 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (282 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 3806200000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 37 / 500, 173 / 2000],
        ds := [1689 / 10000000, 10211 / 10000000, 7309 / 5000000, 19683 / 10000000, 6561 / 2500000, 34993 / 10000000, 23329 / 5000000, 62211 / 10000000, 20737 / 2500000],
        B' := 120343 / 200,
        cert := { m := 1203, r := 43 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (21 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 12), .pdd (83 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 13), .pdd (449 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .pdd (241 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (109 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (59 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (45 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (249 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (136 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (407 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (467 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (105 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (581 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (127 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (384 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (907 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (104) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (117) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (129) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (141) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (161) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (191) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (219) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (246) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (272) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (255) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (312) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (369) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (424) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (476) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 5), .pdd (376) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (466) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (572) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (676) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (776) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_i1_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w19_4 chain_18_G_i1_r8 = true := by
  decide +kernel

def chain_18_G_i1_r9 : WIntervalChainRat := {
  r := 9,
  X := 9974350821600 / 2977,
  Dcell := 461775501,
  W_lo := 21 / 8,
  W_hi := 19 / 4,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000],
    B' := 17401 / 25,
    cert := { m := 1392, r := 2 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 690600000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 1 / 100, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 37 / 500],
        ds := [3419 / 100000000, 1143 / 3125000, 28977 / 20000000, 8319 / 4000000, 2773 / 1000000, 184867 / 50000000, 492979 / 100000000, 328653 / 50000000],
        B' := 121501 / 200,
        cert := { m := 1215, r := 1 / 100, t := 2 }
      },
      closures := [
        ((2, 14), .pdd (217 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (251 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 12), .pdd (167 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (201 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (473 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 10), .pdd (91 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (117 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (29 / 4) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (218 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (517 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (373 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (101 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (13) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (16) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (363 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (23 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (83 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (45 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (289 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (179 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (153 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (121 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (35) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (236 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (607 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (163 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (148 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (469 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (677 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (457 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_i1_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w19_4 chain_18_G_i1_r9 = true := by
  decide +kernel

def chain_18_G_i1_r10 : WIntervalChainRat := {
  r := 10,
  X := 142306780409280 / 589,
  Dcell := 16470692177,
  W_lo := 21 / 8,
  W_hi := 19 / 4,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000],
    B' := 67901 / 100,
    cert := { m := 1358, r := 1 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 51484000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16],
        ds := [3599 / 100000000, 27997 / 25000000, 14961 / 10000000, 20013 / 10000000, 266841 / 100000000, 88947 / 25000000, 29649 / 6250000],
        B' := 118269 / 200,
        cert := { m := 1182, r := 69 / 100, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 13), .pdd (237 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .pdd (133 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (74 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (93 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (541 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (619 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (196 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (242 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (58 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (27 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (71 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (183 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (113 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (269 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (157 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (23) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (63 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (407 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (503 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (601 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (70) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (483 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (663 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (428 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (106) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (126) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_i1_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w19_4 chain_18_G_i1_r10 = true := by
  decide +kernel

def chain_18_G_i1_r11 : WIntervalChainRat := {
  r := 11,
  X := 2220818880734618400 / 2899,
  Dcell := 34271896307633,
  W_lo := 21 / 8,
  W_hi := 19 / 4,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000],
    B' := 138497 / 200,
    cert := { m := 1384, r := 97 / 100, t := 8 }
  },
  steps := [
    {
      lamPrev := 151050000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400],
        ds := [3419 / 100000000, 64173 / 100000000, 159653 / 100000000, 212871 / 100000000, 283829 / 100000000, 378439 / 100000000],
        B' := 123793 / 200,
        cert := { m := 1237, r := 93 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (5 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (283 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (169 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (101 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (118 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (271 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (53 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (681 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (42 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (117 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (228 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (62 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (159 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (98 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (117 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (139 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (203 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (138 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (177 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (218 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (261 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_i1_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w19_4 chain_18_G_i1_r11 = true := by
  decide +kernel

def chain_18_G_i2_r5 : WIntervalChainRat := {
  r := 5,
  X := 31078080 / 75257,
  Dcell := 1199,
  W_lo := 19 / 4,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 36873 / 50,
    cert := { m := 1474, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1450300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 304, 17 / 1000, 27 / 1000, 67 / 2000, 21 / 500, 51 / 1000, 127 / 2000, 131 / 2000, 161 / 2000, 12 / 133],
        ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 38319 / 50000000, 115497 / 100000000, 38499 / 25000000, 205329 / 100000000, 273773 / 100000000, 365031 / 100000000, 121677 / 25000000, 330001 / 50000000, 880003 / 100000000],
        B' := 143497 / 200,
        cert := { m := 1434, r := 97 / 100, t := 6 }
      },
      closures := [
        ((4, 13), .pdd (359 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .pdd (481 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (173 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (511 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (179 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (361 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (117 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (87 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (64 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (431 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (391 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (127 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (94 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (447 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (81 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (263 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (179 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (153 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (277 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (153 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (207 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (221 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (56 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (152 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 157640000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 33 / 500, 161 / 2000, 161 / 2000, 207 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 169263 / 10000000],
        B' := 139583 / 200,
        cert := { m := 1395, r := 83 / 100, t := 6 }
      },
      closures := [
        ((3, 14), .pdd (49 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .pdd (153 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (33 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (221 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .pdd (57 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (33 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (23 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (129 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (863 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (257 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (769 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (107 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (15) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (321 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (53 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (79 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (221 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (123 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (58 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (191 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (143 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (751 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (86 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (162 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (267 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (119 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (273 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (257 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 5), .pdd (617 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 6), .pdd (383 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 17921000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 27 / 1000, 39 / 1000, 51 / 1000, 1 / 16, 33 / 500, 161 / 2000, 17 / 200, 13 / 125, 13 / 125],
        ds := [3419 / 100000000, 6739 / 50000000, 5357 / 6250000, 114283 / 100000000, 76189 / 50000000, 203171 / 100000000, 54179 / 20000000, 180597 / 50000000, 60199 / 12500000, 642123 / 100000000, 214041 / 25000000, 71347 / 6250000],
        B' := 68153 / 100,
        cert := { m := 1363, r := 3 / 50, t := 2 }
      },
      closures := [
        ((2, 16), .pdd (21 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (243 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (301 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 11), .pdd (16 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (17 / 4) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (109 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 9), .pdd (88 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (122 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (641 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (213 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (109 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (116 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (139 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (193 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (127 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (84 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (551 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (459 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (69 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (191 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (151 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (147 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (49 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (367 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (509 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (63 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (49 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (204 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (306 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (25 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (154 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (601 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (17) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (42) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (409 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 5), .pdd (238 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 6), .pdd (118) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 2901400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 41 / 2000, 33 / 1000, 21 / 500, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 13 / 125, 243 / 2000],
        ds := [3419 / 100000000, 28977 / 100000000, 58091 / 50000000, 15491 / 10000000, 206547 / 100000000, 275397 / 100000000, 367197 / 100000000, 489597 / 100000000, 652797 / 100000000, 870397 / 100000000, 116053 / 10000000, 789171 / 50000000],
        B' := 64709 / 100,
        cert := { m := 1294, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (207 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 12), .pdd (251 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (31 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (373 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 10), .pdd (327 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (407 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (259 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (639 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (423 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (146 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (761 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (237 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (121 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (119 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (179 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (62 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (161 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (201 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (51 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (147 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (249 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (75 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (259 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (135 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 5), .pdd (27 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (138 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (234 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (141 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (195 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (118 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (483 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (821 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (123) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 4), .pdd (711 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 5), .pdd (78) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 6), .pdd (159) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 63180000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000, 13 / 100],
        ds := [3599 / 100000000, 99303 / 100000000, 33101 / 25000000, 176539 / 100000000, 117693 / 50000000, 39231 / 12500000, 13077 / 3125000, 4359 / 781250, 743937 / 100000000, 991917 / 100000000, 330639 / 25000000, 110213 / 6250000],
        B' := 124791 / 200,
        cert := { m := 1247, r := 91 / 100, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 13), .pdd (59 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .pdd (133 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (74 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (116 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (27 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (617 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (909 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (52 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (58 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (67 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (181 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (106 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (241 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (269 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (313 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((11, 4), .pdd (288) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (433) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (592) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (754) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 4), .pdd (436) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 5), .pdd (654) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((12, 6), .pdd (894) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 4835100000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000, 13 / 100],
        ds := [1689 / 10000000, 9909 / 10000000, 13213 / 10000000, 8809 / 5000000, 23491 / 10000000, 15661 / 5000000, 41763 / 10000000, 13921 / 2500000, 37123 / 5000000, 19799 / 2000000, 65997 / 5000000, 175993 / 10000000],
        B' := 15256 / 25,
        cert := { m := 1220, r := 12 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (9 / 5) { m := 1247, r := 0, t := 1 } 624 0 0 1),
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 12), .pdd (67 / 20) { m := 1247, r := 0, t := 1 } 624 0 0 1),
        ((2, 13), .pdd (369 / 100) { m := 1247, r := 0, t := 1 } 624 0 0 1),
        ((2, 14), .pdd (201 / 50) { m := 1247, r := 0, t := 1 } 624 0 0 1),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_G_i2_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w9_1 chain_18_G_i2_r5 = true := by
  decide +kernel

def chain_18_G_i2_r6 : WIntervalChainRat := {
  r := 6,
  X := 210254400 / 4183,
  Dcell := 73005,
  W_lo := 19 / 4,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000],
    B' := 29623 / 40,
    cert := { m := 1481, r := 3 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 1025500000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 304, 9 / 500, 27 / 1000, 67 / 2000, 83 / 2000, 51 / 1000, 127 / 2000, 13 / 200, 161 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 84769 / 100000000, 56513 / 50000000, 75351 / 50000000, 200937 / 100000000, 267917 / 100000000, 357223 / 100000000, 238149 / 50000000, 902009 / 100000000],
        B' := 143111 / 200,
        cert := { m := 1431, r := 11 / 100, t := 2 }
      },
      closures := [
        ((4, 12), .pdd (257 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (357 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .pdd (119 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (377 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (111 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (771 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (88 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (6) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (947 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (139 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (431 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (157 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (67 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (211 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (217 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (79 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (269 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (173 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (74 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (27) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (151 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (103 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (44) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (54 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (293 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 63614000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 23 / 1000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 143 / 2000, 161 / 2000, 171 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 105917 / 100000000, 141223 / 100000000, 94149 / 50000000, 50213 / 20000000, 167377 / 50000000, 446339 / 100000000, 595119 / 100000000, 198373 / 25000000],
        B' := 27821 / 40,
        cert := { m := 1391, r := 1 / 20, t := 2 }
      },
      closures := [
        ((3, 14), .pdd (149 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 11), .pdd (11 / 4) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (189 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (497 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 10), .pdd (101 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (589 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (81 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (53 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (609 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (471 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (137 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (189 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (777 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (25 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (97 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (283 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (383 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (14) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (113 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (35) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (753 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (83 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (61 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (246 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (77 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (34) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (623 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (62 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (184 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (813 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 6873400000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 27 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000, 161 / 2000, 187 / 2000, 13 / 125],
        ds := [3419 / 100000000, 6739 / 50000000, 9869 / 10000000, 78067 / 50000000, 208179 / 100000000, 277573 / 100000000, 185049 / 50000000, 98693 / 20000000, 328977 / 50000000, 109659 / 12500000, 36553 / 3125000],
        B' := 132151 / 200,
        cert := { m := 1321, r := 51 / 100, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 13), .pdd (303 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (371 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 11), .pdd (83 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (541 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (681 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 9), .pdd (389 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (557 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (761 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (993 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (25 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (573 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (839 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (12) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (82 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (107 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (701 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (113 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (83 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (237 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (65 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (747 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (14) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (113 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (331 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (473 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (167 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (156 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (252 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (369 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (25 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (293 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (274 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (443 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (119 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (278 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (104) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 144310000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000],
        ds := [3419 / 100000000, 64173 / 100000000, 8523 / 6250000, 2841 / 1562500, 242433 / 100000000, 80811 / 25000000, 26937 / 6250000, 8979 / 1562500, 766209 / 100000000, 255403 / 25000000, 27243 / 2000000],
        B' := 126567 / 200,
        cert := { m := 1265, r := 67 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (66 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (149 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (181 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (43 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (143 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (587 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (367 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (899 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (107 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (62 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (111 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (137 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (171 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (21) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (249 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (19) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (247 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (61 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (381 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (467 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (278 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 5), .pdd (137 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (107) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (150) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (195) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (240) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (120) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (187) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (262) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (341) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 4), .pdd (108) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 5), .pdd (197) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 6), .pdd (307) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((11, 7), .pdd (430) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 6484600000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000],
        ds := [1439 / 10000000, 10129 / 10000000, 6753 / 5000000, 2251 / 1250000, 24011 / 10000000, 6403 / 2000000, 42687 / 10000000, 14229 / 2500000, 4743 / 625000, 20237 / 2000000, 67457 / 5000000],
        B' := 61657 / 100,
        cert := { m := 1233, r := 7 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (99 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 12), .pdd (92 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 13), .pdd (201 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .pdd (87 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_G_i2_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w9_1 chain_18_G_i2_r6 = true := by
  decide +kernel

def chain_18_G_i2_r7 : WIntervalChainRat := {
  r := 7,
  X := 17871566400 / 10463,
  Dcell := 1241081,
  W_lo := 19 / 4,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000],
    B' := 72799 / 100,
    cert := { m := 1455, r := 49 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 126710000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 3 / 50, 127 / 2000, 161 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 111513 / 100000000, 29737 / 20000000, 198247 / 100000000, 26433 / 10000000, 352441 / 100000000, 234961 / 50000000, 489551 / 50000000],
        B' := 67647 / 100,
        cert := { m := 1352, r := 47 / 50, t := 6 }
      },
      closures := [
        ((3, 14), .pdd (253 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .pdd (79 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (343 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (229 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .pdd (589 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (321 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (239 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (669 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (893 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (463 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (749 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (56 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (78 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (132 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (477 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (77 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (23) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (136 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (56 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (101 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (163 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (147 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (301 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (272 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (429 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (103 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (423 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 413780000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 3 / 250, 49 / 2000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000],
        ds := [3419 / 100000000, 27087 / 50000000, 35259 / 25000000, 188049 / 100000000, 62683 / 25000000, 33431 / 10000000, 445747 / 100000000, 59433 / 10000000, 792441 / 100000000, 1056589 / 100000000],
        B' := 625,
        cert := { m := 1250, r := 0, t := 1 }
      },
      closures := [
        ((2, 14), .pdd (109 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (5 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (279 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (17 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (101 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (471 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (393 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (26 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (329 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (803 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (191 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (163 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (917 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (121 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (153 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (187 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (977 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (29 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (102 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (27) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (171 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (417 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (41 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (61 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (43) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (284 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (359 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (131 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (409 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (609 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (428 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (113) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 5), .pdd (27) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (246 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (77) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (114) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (161) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 5), .pdd (237 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 6), .pdd (431 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 7), .pdd (135) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((10, 8), .pdd (201) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 1358900000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000],
        ds := [1531 / 5000000, 8839 / 10000000, 111 / 80000, 37 / 20000, 24667 / 10000000, 3289 / 1000000, 21927 / 5000000, 58473 / 10000000, 19491 / 2500000, 6497 / 625000],
        B' := 15051 / 25,
        cert := { m := 1204, r := 2 / 25, t := 2 }
      },
      closures := [
        ((1, 15), .pdd (52 / 25) { m := 1250, r := 0, t := 1 } 625 0 0 1),
        ((1, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 12), .pdd (251 / 50) { m := 1250, r := 0, t := 1 } 625 0 0 1),
        ((2, 13), .pdd (134 / 25) { m := 1250, r := 0, t := 1 } 625 0 0 1),
        ((2, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (123 / 10) { m := 1250, r := 0, t := 1 } 625 0 0 1),
        ((3, 12), .pdd (133 / 10) { m := 1250, r := 0, t := 1 } 625 0 0 1),
        ((3, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_G_i2_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w9_1 chain_18_G_i2_r7 = true := by
  decide +kernel

def chain_18_G_i2_r8 : WIntervalChainRat := {
  r := 8,
  X := 3520359144000 / 47107,
  Dcell := 27163265,
  W_lo := 19 / 4,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000],
    B' := 17844 / 25,
    cert := { m := 1427, r := 13 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 13046000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 27 / 1000, 37 / 1000, 49 / 1000, 7 / 125, 127 / 2000, 161 / 2000],
        ds := [3419 / 100000000, 6739 / 50000000, 9869 / 10000000, 155273 / 100000000, 207031 / 100000000, 138021 / 50000000, 368057 / 100000000, 490743 / 100000000, 489551 / 50000000],
        B' := 128101 / 200,
        cert := { m := 1281, r := 1 / 100, t := 2 }
      },
      closures := [
        ((2, 16), .pdd (219 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (51 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (63 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 11), .pdd (169 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (112 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (143 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 9), .pdd (71 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (531 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (371 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (197 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .pdd (63 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (17 / 4) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (697 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (52 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (29 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (193 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (271 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (101 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (83 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (124 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (173 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (123 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (23) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (377 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (563 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (163 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (92 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (172 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (282 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    },
    {
      lamPrev := 3806200000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200],
        ds := [1689 / 10000000, 10211 / 10000000, 7113 / 5000000, 18969 / 10000000, 6323 / 2500000, 33723 / 10000000, 11241 / 2500000, 3747 / 625000, 79937 / 10000000],
        B' := 59743 / 100,
        cert := { m := 1194, r := 43 / 50, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (21 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 12), .pdd (83 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 13), .pdd (449 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .pdd (241 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (109 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (59 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (45 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (249 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (136 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (407 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (467 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (105 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (581 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (127 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (384 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (907 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (104) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (117) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (129) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (141) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (161) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (191) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (219) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (246) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (272) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (262) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (322) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (380) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (436) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (490) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 5), .pdd (398) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 6), .pdd (493) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 7), .pdd (605) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 8), .pdd (714) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((9, 9), .pdd (820) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_i2_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w9_1 chain_18_G_i2_r8 = true := by
  decide +kernel

def chain_18_G_i2_r9 : WIntervalChainRat := {
  r := 9,
  X := 5440554993600 / 2389,
  Dcell := 461775501,
  W_lo := 19 / 4,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000],
    B' := 138513 / 200,
    cert := { m := 1385, r := 13 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 690600000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 1 / 100, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000],
        ds := [3419 / 100000000, 1143 / 3125000, 28977 / 20000000, 101697 / 50000000, 33899 / 12500000, 36159 / 10000000, 482121 / 100000000, 160707 / 25000000],
        B' := 60503 / 100,
        cert := { m := 1210, r := 3 / 50, t := 2 }
      },
      closures := [
        ((2, 14), .pdd (217 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (251 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 12), .pdd (167 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (201 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (473 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 10), .pdd (91 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (117 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (29 / 4) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (218 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (517 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (373 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (101 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (13) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (16) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (363 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (23 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (83 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (45 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (289 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (179 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (153 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (121 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (35) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (236 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (607 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 6), .pdd (167 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 7), .pdd (152 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 8), .pdd (483 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 9), .pdd (697 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((8, 10), .pdd (941 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_i2_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w9_1 chain_18_G_i2_r9 = true := by
  decide +kernel

def chain_18_G_i2_r10 : WIntervalChainRat := {
  r := 10,
  X := 66706303316850 / 539,
  Dcell := 16470692177,
  W_lo := 19 / 4,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000],
    B' := 67299 / 100,
    cert := { m := 1345, r := 49 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 51484000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16],
        ds := [3599 / 100000000, 27997 / 25000000, 14961 / 10000000, 20013 / 10000000, 266841 / 100000000, 88947 / 25000000, 29649 / 6250000],
        B' := 23413 / 40,
        cert := { m := 1170, r := 13 / 20, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1238, r := 0, t := 1 }),
        ((2, 13), .pdd (237 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .pdd (133 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (74 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (93 / 20) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (541 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (619 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (196 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (242 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (58 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (27 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (71 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (183 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (113 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (269 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (157 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (23) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (63 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (407 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (503 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (601 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (70) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 7), .pdd (483 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 8), .pdd (663 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 9), .pdd (428 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 10), .pdd (106) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((7, 11), .pdd (126) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_i2_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w9_1 chain_18_G_i2_r10 = true := by
  decide +kernel

def chain_18_G_i2_r11 : WIntervalChainRat := {
  r := 11,
  X := 111040944036730920 / 283,
  Dcell := 34271896307633,
  W_lo := 19 / 4,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000],
    B' := 137293 / 200,
    cert := { m := 1372, r := 93 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 151050000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400],
        ds := [3419 / 100000000, 64173 / 100000000, 159653 / 100000000, 212871 / 100000000, 283829 / 100000000, 378439 / 100000000],
        B' := 122589 / 200,
        cert := { m := 1225, r := 89 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (5 / 2) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 15), .pdd (283 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((2, 16), .dmax { m := 1238, r := 0, t := 1 }),
        ((3, 11), .pdd (169 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 12), .pdd (101 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 13), .pdd (118 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 14), .pdd (271 / 50) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((3, 15), .dmax { m := 1238, r := 0, t := 1 }),
        ((4, 9), .pdd (53 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 10), .pdd (681 / 100) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 11), .pdd (42 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 12), .pdd (10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 13), .pdd (117 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((4, 14), .dmax { m := 1238, r := 0, t := 1 }),
        ((5, 8), .pdd (228 / 25) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 9), .pdd (62 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 10), .pdd (159 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 11), .pdd (98 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 12), .pdd (117 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((5, 13), .dmax { m := 1238, r := 0, t := 1 }),
        ((6, 7), .pdd (139 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 8), .pdd (203 / 10) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 9), .pdd (138 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 10), .pdd (177 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 11), .pdd (218 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1),
        ((6, 12), .pdd (261 / 5) { m := 1252, r := 0, t := 1 } 626 0 0 1)
      ]
    }
  ]
}

theorem chain_18_G_i2_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_G facsBase18
      B_tgt_eighteen_W_G (some B_mid3_eighteen_W_G) caps_18_w9_1 chain_18_G_i2_r11 = true := by
  decide +kernel

private def Wlo_18_G (iv : Fin 3) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | 1 => 21 / 8
  | _ => 19 / 4

private def Whi_18_G (iv : Fin 3) : ℚ :=
  match iv.1 with
  | 0 => 21 / 8
  | 1 => 19 / 4
  | _ => 9

private def capsOf_18_G (iv : Fin 3) : List ℚ :=
  match iv.1 with
  | 0 => caps_18_w21_8
  | 1 => caps_18_w19_4
  | _ => caps_18_w9_1

private def chainOf_18_G (iv : Fin 3) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | 0, 0 => chain_18_G_i0_r5
  | 0, 1 => chain_18_G_i0_r6
  | 0, 2 => chain_18_G_i0_r7
  | 0, 3 => chain_18_G_i0_r8
  | 0, 4 => chain_18_G_i0_r9
  | 0, 5 => chain_18_G_i0_r10
  | 0, _ => chain_18_G_i0_r11
  | 1, 0 => chain_18_G_i1_r5
  | 1, 1 => chain_18_G_i1_r6
  | 1, 2 => chain_18_G_i1_r7
  | 1, 3 => chain_18_G_i1_r8
  | 1, 4 => chain_18_G_i1_r9
  | 1, 5 => chain_18_G_i1_r10
  | 1, _ => chain_18_G_i1_r11
  | _, 0 => chain_18_G_i2_r5
  | _, 1 => chain_18_G_i2_r6
  | _, 2 => chain_18_G_i2_r7
  | _, 3 => chain_18_G_i2_r8
  | _, 4 => chain_18_G_i2_r9
  | _, 5 => chain_18_G_i2_r10
  | _, _ => chain_18_G_i2_r11

private def ivList_18_G : List (Fin 3) := List.finRange 3

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` Endpoint for `n = 18` (`k = 19`):**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetI` (Stage 1 `FastGenum` plugs in as a one-liner),
ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_eighteen_multirank_W_G_of_primeDivs
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 18 GenumCaps.genumCaps18_SetI)
    (hprime_divs : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_eighteen_W_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_eighteen_W_G primes_eighteen_W_G
    620 16 556 10000 modulus_eighteen_W_G primes_eighteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_eighteen_W_G.toFinset, q) = NQ_eighteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_eighteen_W_G_eq.symm)
  have hlog_ge : (B_tgt_eighteen_W_G : ℝ) ≤ Real.log ((232792560 * NQ_eighteen_W_G : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      232792560 * NQ_eighteen_W_G ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_18_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 18) (M := 128)
    (by omega) hprev
    (D := 232792560) (N_Q := NQ_eighteen_W_G) (Q := primes_eighteen_W_G.toFinset) (facs := facsBase18)
    (tab := GcdShiftGen.dmaxTable 18) (Mn := StagedCells.sharpM_18)
    (B_tgt := B_tgt_eighteen_W_G) (B_prior := (some B_mid3_eighteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_18_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_eighteen_W_G_m3 hprev hgenum hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_18_ok sharpM_18_bound_staged
    ivList_18_G Wlo_18_G Whi_18_G capsOf_18_G (fun _ => Fin 7) chainOf_18_G
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (21 / 8 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_18_G], by norm_num [Wlo_18_G]; linarith, by norm_num [Whi_18_G]; linarith⟩
    · push Not at h0
      by_cases h1 : w ≤ (19 / 4 : ℝ)
      · exact ⟨⟨1, by omega⟩, by simp [ivList_18_G], by norm_num [Wlo_18_G]; linarith, by norm_num [Whi_18_G]; linarith⟩
      · push Not at h1
        exact ⟨⟨2, by omega⟩, by simp [ivList_18_G], by norm_num [Wlo_18_G]; linarith, by norm_num [Whi_18_G]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk <;> interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
    have hpart := exists_dual_basis_genum_18 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_18_zero_4 a hra ha_le; omega
      · have hrow : effCapG_18 5 a ≤ 1199 := effCapG_18_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_18_G iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_18_G iv ⟨0, by omega⟩).Dcell = 1199 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 6 a ≤ 73005 := effCapG_18_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_18_G iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_18_G iv ⟨1, by omega⟩).Dcell = 73005 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 7 a ≤ 1241081 := effCapG_18_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_18_G iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_18_G iv ⟨2, by omega⟩).Dcell = 1241081 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 8 a ≤ 27163265 := effCapG_18_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_18_G iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_18_G iv ⟨3, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 9 a ≤ 461775501 := effCapG_18_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_18_G iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_18_G iv ⟨4, by omega⟩).Dcell = 461775501 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 10 a ≤ 16470692177 := effCapG_18_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_18_G iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_18_G iv ⟨5, by omega⟩).Dcell = 16470692177 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_18 11 a ≤ 34271896307633 := effCapG_18_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_18_G iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_18_G iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_18_G iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      have hDc_eq : (chainOf_18_G iv ⟨6, by omega⟩).Dcell = 34271896307633 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 18) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 18) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_18_G ⟨0, hiv⟩ ⟨0, hck⟩ = chain_18_G_i0_r5 from rfl]; dsimp only [chain_18_G_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (4627 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨0, hiv⟩ ⟨1, hck⟩ = chain_18_G_i0_r6 from rfl]; dsimp only [chain_18_G_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (3671 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨0, hiv⟩ ⟨2, hck⟩ = chain_18_G_i0_r7 from rfl]; dsimp only [chain_18_G_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (290) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨0, hiv⟩ ⟨3, hck⟩ = chain_18_G_i0_r8 from rfl]; dsimp only [chain_18_G_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨0, hiv⟩ ⟨4, hck⟩ = chain_18_G_i0_r9 from rfl]; dsimp only [chain_18_G_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨0, hiv⟩ ⟨5, hck⟩ = chain_18_G_i0_r10 from rfl]; dsimp only [chain_18_G_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (381 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_18_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨0, hiv⟩ ⟨6, hck⟩ = chain_18_G_i0_r11 from rfl]; dsimp only [chain_18_G_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (25 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_18_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_18_G ⟨1, hiv⟩ ⟨0, hck⟩ = chain_18_G_i1_r5 from rfl]; dsimp only [chain_18_G_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (72539 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r5_w21_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨1, hiv⟩ ⟨1, hck⟩ = chain_18_G_i1_r6 from rfl]; dsimp only [chain_18_G_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (4761 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r6_w21_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨1, hiv⟩ ⟨2, hck⟩ = chain_18_G_i1_r7 from rfl]; dsimp only [chain_18_G_i1_r7]
        exact MultiRankShapeCert.schurW (by omega) (7812 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r7_w21_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨1, hiv⟩ ⟨3, hck⟩ = chain_18_G_i1_r8 from rfl]; dsimp only [chain_18_G_i1_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨1, hiv⟩ ⟨4, hck⟩ = chain_18_G_i1_r9 from rfl]; dsimp only [chain_18_G_i1_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨1, hiv⟩ ⟨5, hck⟩ = chain_18_G_i1_r10 from rfl]; dsimp only [chain_18_G_i1_r10]
        exact MultiRankShapeCert.schurW (by omega) (1767 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r10_w21_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨1, hiv⟩ ⟨6, hck⟩ = chain_18_G_i1_r11 from rfl]; dsimp only [chain_18_G_i1_r11]
        exact MultiRankShapeCert.schurW (by omega) (2899 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r11_w21_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_18_G ⟨2, hiv⟩ ⟨0, hck⟩ = chain_18_G_i2_r5 from rfl]; dsimp only [chain_18_G_i2_r5]
        exact MultiRankShapeCert.directW (by omega) (75257 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r5_w19_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨2, hiv⟩ ⟨1, hck⟩ = chain_18_G_i2_r6 from rfl]; dsimp only [chain_18_G_i2_r6]
        exact MultiRankShapeCert.directW (by omega) (37647 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r6_w19_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨2, hiv⟩ ⟨2, hck⟩ = chain_18_G_i2_r7 from rfl]; dsimp only [chain_18_G_i2_r7]
        exact MultiRankShapeCert.directW (by omega) (94167 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r7_w19_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨2, hiv⟩ ⟨3, hck⟩ = chain_18_G_i2_r8 from rfl]; dsimp only [chain_18_G_i2_r8]
        exact MultiRankShapeCert.directW (by omega) (47107 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r8_w19_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨2, hiv⟩ ⟨4, hck⟩ = chain_18_G_i2_r9 from rfl]; dsimp only [chain_18_G_i2_r9]
        exact MultiRankShapeCert.schurW (by omega) (26279 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r9_w19_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨2, hiv⟩ ⟨5, hck⟩ = chain_18_G_i2_r10 from rfl]; dsimp only [chain_18_G_i2_r10]
        exact MultiRankShapeCert.schurW (by omega) (4312 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r10_w19_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_G ⟨2, hiv⟩ ⟨6, hck⟩ = chain_18_G_i2_r11 from rfl]; dsimp only [chain_18_G_i2_r11]
        exact MultiRankShapeCert.schurW (by omega) (566 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r11_w19_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_18_w21_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_G, caps_18_w21_8] using hRle) (by simpa [capsOf_18_G, caps_18_w21_8] using hcap_ne) s hs
      simpa [Whi_18_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_18_w19_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_G, caps_18_w19_4] using hRle) (by simpa [capsOf_18_G, caps_18_w19_4] using hcap_ne) s hs
      simpa [Whi_18_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_18_w9_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_G, caps_18_w9_1] using hRle) (by simpa [capsOf_18_G, caps_18_w9_1] using hcap_ne) s hs
      simpa [Whi_18_G] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_18_G_i0_r5_ok
      · exact chain_18_G_i0_r6_ok
      · exact chain_18_G_i0_r7_ok
      · exact chain_18_G_i0_r8_ok
      · exact chain_18_G_i0_r9_ok
      · exact chain_18_G_i0_r10_ok
      · exact chain_18_G_i0_r11_ok
    · interval_cases ck
      · exact chain_18_G_i1_r5_ok
      · exact chain_18_G_i1_r6_ok
      · exact chain_18_G_i1_r7_ok
      · exact chain_18_G_i1_r8_ok
      · exact chain_18_G_i1_r9_ok
      · exact chain_18_G_i1_r10_ok
      · exact chain_18_G_i1_r11_ok
    · interval_cases ck
      · exact chain_18_G_i2_r5_ok
      · exact chain_18_G_i2_r6_ok
      · exact chain_18_G_i2_r7_ok
      · exact chain_18_G_i2_r8_ok
      · exact chain_18_G_i2_r9_ok
      · exact chain_18_G_i2_r10_ok
      · exact chain_18_G_i2_r11_ok

end LonelyRunner.NineteenWCerts.TrackGSetI
