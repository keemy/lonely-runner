module

public import LonelyRunner.Sieve.FlagDispatch
public import LonelyRunner.Sieve.StagedCells
public import LonelyRunner.Sieve.SchurShapeWCerts18
public import LonelyRunner.Sieve.RelationCaps
public import LonelyRunner.Sieve.RelationRankSchur
public import LonelyRunner.Sieve.ProductBoundExt

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 19` (`n = 18`) Certificates

Generated deterministically by `scripts/emit_multirank_w_certs.py`.
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 128,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 762.0000`
- **Track `P` (pure-kernel, zero `GenumCaps`):** `113` primes `[29..677]`, `ln(D · ∏ Q) = 646.9991 > B_tgt = 646.9700` across `1` `W`-intervals.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.NineteenWCerts.TrackP

open scoped BigOperators Matrix
open LonelyRunner.FlagDispatch
open LonelyRunner.WeightedRounding
open LonelyRunner.SchurShapeW
open LonelyRunner.SchurShapeWCerts
open LonelyRunner.RppWSlice
open LonelyRunner.RelationCaps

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

/-! ## §3  Track `P` (Pure-Kernel, Zero `GenumCaps`, `113` primes, `B_tgt = 646.9700`) -/

def B_tgt_eighteen_W_P : ℚ := 64697 / 100
def primes_eighteen_W_P : List ℕ := [
  29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
  373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461,
  463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
  577, 587, 593, 599, 601, 607, 613, 617, 619, 641, 643, 647, 653, 659, 661, 673,
  677
]
def NQ_eighteen_W_P : ℕ := 418007867942305550025970357270866463372638965098012363284801790195816360786368575795202296605633046230715839294064649031853033729177806142104312230449977665377967977511779027805982441366803875396969777248444351378578751187149890320640992152237908602935290890312374481516123
def modulus_eighteen_W_P : ℕ := 97309121678431241292753705953199617426662858640916948960719017832266991917342353862919178344704627252646690861813902453626589265581648187004186631165760252666160533082989470037265835840828173171581610688295116574958876650459662071461237404059372472723329880700496855230810954444880

theorem primes_eighteen_W_P_primeCert_ok :
    StagedCells.checkPrimeCert 232792560 B_tgt_eighteen_W_P primes_eighteen_W_P
      647 1 3 100 modulus_eighteen_W_P = true := by
  decide +kernel

private theorem mod_eighteen_W_P_eq : 232792560 * NQ_eighteen_W_P = modulus_eighteen_W_P := by
  decide +kernel

def B_mid0_eighteen_W_P : ℚ := 716

def chain_18_P_m0_r0 : WIntervalChainRat := {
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
        Rs := [1 / 342, 13 / 2000, 13 / 1000, 17 / 1000, 3 / 125, 33 / 1000, 41 / 1000, 49 / 1000, 51 / 1000, 127 / 2000, 11 / 152, 12 / 133, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [3419 / 100000000, 6739 / 50000000, 8459 / 20000000, 28197 / 50000000, 2997 / 3125000, 999 / 781250, 666 / 390625, 888 / 390625, 60621 / 20000000, 14121 / 3125000, 602497 / 100000000, 1161269 / 100000000, 389029 / 20000000, 3485031 / 100000000, 6894047 / 100000000, 7967039 / 50000000, 48533157 / 100000000],
        B' := 77717 / 100,
        cert := { m := 1554, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((5, 11), .pdd (3160000) { m := 1586, r := 7 / 10, t := 2 } 794 2 3 10),
        ((5, 12), .pdd (1330000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((5, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((6, 10), .pdd (19100000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((6, 11), .pdd (6660000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((6, 12), .pdd (2810000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((7, 9), .pdd (160000000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((7, 10), .pdd (42600000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((7, 11), .pdd (14800000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((8, 8), .pdd (1920000000) { m := 1586, r := 7 / 10, t := 2 } 794 4 15 100),
        ((8, 9), .pdd (349000000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((8, 10), .pdd (93200000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((9, 8), .pdd (5850000000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((9, 9), .pdd (1070000000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((10, 7), .pdd (92000000000) { m := 1586, r := 0, t := 1 } 794 0 0 1),
        ((10, 8), .pdd (9450000000) { m := 1586, r := 0, t := 1 } 794 0 0 1)
      ]
    },
    {
      lamPrev := 55269000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 17 / 2000, 13 / 1000, 37 / 2000, 27 / 1000, 69 / 2000, 83 / 2000, 51 / 1000, 127 / 2000, 127 / 2000, 79 / 1000, 12 / 133, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [3419 / 100000000, 25477 / 100000000, 4837 / 12500000, 69293 / 100000000, 6657 / 6250000, 142017 / 100000000, 189357 / 100000000, 252477 / 100000000, 84159 / 25000000, 28053 / 6250000, 352113 / 50000000, 938969 / 100000000, 389029 / 20000000, 3485031 / 100000000, 6894047 / 100000000, 7967039 / 50000000, 48533157 / 100000000],
        B' := 19156 / 25,
        cert := { m := 1532, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1432, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 12), .pdd (186000) { m := 1554, r := 3 / 10, t := 2 } 778 4 2 10),
        ((4, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((5, 11), .pdd (896000) { m := 1554, r := 0, t := 1 } 778 0 0 1),
        ((5, 12), .pdd (417000) { m := 1554, r := 0, t := 1 } 778 0 0 1),
        ((5, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((6, 9), .pdd (17500000) { m := 1554, r := 0, t := 1 } 778 8 1 10),
        ((6, 10), .pdd (5400000) { m := 1554, r := 0, t := 1 } 778 0 0 1),
        ((6, 11), .pdd (2110000) { m := 1554, r := 0, t := 1 } 778 0 0 1),
        ((6, 12), .pdd (983000) { m := 1554, r := 0, t := 1 } 778 0 0 1),
        ((7, 8), .pdd (189000000) { m := 1554, r := 3 / 10, t := 2 } 778 8 103 1000),
        ((7, 9), .pdd (41600000) { m := 1554, r := 0, t := 1 } 778 0 0 1),
        ((7, 10), .pdd (12800000) { m := 1554, r := 0, t := 1 } 778 0 0 1),
        ((7, 11), .pdd (5020000) { m := 1554, r := 0, t := 1 } 778 0 0 1),
        ((8, 8), .pdd (381000000) { m := 1554, r := 0, t := 1 } 778 0 0 1),
        ((8, 9), .pdd (83700000) { m := 1554, r := 0, t := 1 } 778 0 0 1),
        ((8, 10), .pdd (25800000) { m := 1554, r := 0, t := 1 } 778 0 0 1),
        ((9, 7), .pdd (4930000000) { m := 1554, r := 0, t := 1 } 778 1 8 10),
        ((9, 8), .pdd (651000000) { m := 1554, r := 0, t := 1 } 778 0 0 1),
        ((9, 9), .pdd (143000000) { m := 1554, r := 0, t := 1 } 778 0 0 1),
        ((11, 6), .pdd (385000000000) { m := 1554, r := 3 / 10, t := 2 } 778 16 518 10000),
        ((11, 7), .pdd (22500000000) { m := 1554, r := 0, t := 1 } 778 0 0 1)
      ]
    },
    {
      lamPrev := 16396000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 19 / 2000, 13 / 1000, 43 / 2000, 31 / 1000, 41 / 1000, 51 / 1000, 109 / 2000, 127 / 2000, 143 / 2000, 161 / 2000, 12 / 133, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [3419 / 100000000, 13751 / 50000000, 3667 / 10000000, 21569 / 25000000, 23007 / 20000000, 7669 / 5000000, 204507 / 100000000, 68169 / 25000000, 22723 / 6250000, 242379 / 50000000, 80793 / 12500000, 26931 / 3125000, 389029 / 20000000, 3485031 / 100000000, 6894047 / 100000000, 7967039 / 50000000, 48533157 / 100000000],
        B' := 15229 / 20,
        cert := { m := 1522, r := 9 / 10, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1432, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 12), .pdd (78800) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((4, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((5, 10), .pdd (817000) { m := 1532, r := 2 / 5, t := 2 } 767 4 19 100),
        ((5, 11), .pdd (346000) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((5, 12), .pdd (171000) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((5, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((6, 9), .pdd (5020000) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((6, 10), .pdd (1710000) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((6, 11), .pdd (723000) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((6, 12), .pdd (359000) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((7, 8), .pdd (41400000) { m := 1532, r := 0, t := 1 } 767 1 7 10),
        ((7, 9), .pdd (10300000) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((7, 10), .pdd (3520000) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((7, 11), .pdd (1490000) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((8, 7), .pdd (733000000) { m := 1532, r := 2 / 5, t := 2 } 767 8 95 1000),
        ((8, 8), .pdd (115000000) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((8, 9), .pdd (28600000) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((8, 10), .pdd (9740000) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((10, 6), .pdd (43400000000) { m := 1532, r := 2 / 5, t := 2 } 767 8 95 1000),
        ((10, 7), .pdd (3210000000) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((10, 8), .pdd (502000000) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((11, 6), .pdd (86500000000) { m := 1532, r := 0, t := 1 } 767 0 0 1),
        ((11, 7), .pdd (6400000000) { m := 1532, r := 0, t := 1 } 767 0 0 1)
      ]
    },
    {
      lamPrev := 9629600000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 19 / 2000, 27 / 2000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 3 / 50, 127 / 2000, 157 / 2000, 161 / 2000, 12 / 133, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [3419 / 100000000, 29773 / 100000000, 19849 / 50000000, 21533 / 25000000, 114843 / 100000000, 49 / 32000, 204167 / 100000000, 272223 / 100000000, 90741 / 25000000, 30247 / 6250000, 64527 / 10000000, 21509 / 2500000, 389029 / 20000000, 3485031 / 100000000, 6894047 / 100000000, 7967039 / 50000000, 48533157 / 100000000],
        B' := 15203 / 20,
        cert := { m := 1520, r := 3 / 10, t := 4 }
      },
      closures := [
        ((3, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1432, r := 0, t := 1 }),
        ((5, 10), .pdd (518000) { m := 1522, r := 0, t := 1 } 762 0 0 1),
        ((5, 11), .pdd (227000) { m := 1522, r := 0, t := 1 } 762 0 0 1),
        ((5, 12), .pdd (116000) { m := 1522, r := 0, t := 1 } 762 0 0 1),
        ((5, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((8, 7), .pdd (333000000) { m := 1522, r := 9 / 10, t := 2 } 762 1 55 100),
        ((8, 8), .pdd (56100000) { m := 1522, r := 0, t := 1 } 762 0 0 1),
        ((8, 9), .pdd (14800000) { m := 1522, r := 0, t := 1 } 762 0 0 1),
        ((8, 10), .pdd (5270000) { m := 1522, r := 0, t := 1 } 762 0 0 1),
        ((10, 6), .pdd (16800000000) { m := 1522, r := 9 / 10, t := 2 } 762 2 27 100),
        ((10, 7), .pdd (1380000000) { m := 1522, r := 0, t := 1 } 762 0 0 1),
        ((10, 8), .pdd (232000000) { m := 1522, r := 0, t := 1 } 762 0 0 1)
      ]
    },
    {
      lamPrev := 8340700000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 19 / 2000, 7 / 500, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 31 / 500, 127 / 2000, 161 / 2000, 161 / 2000, 12 / 133, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [3419 / 100000000, 3213 / 10000000, 42841 / 100000000, 85983 / 100000000, 22929 / 20000000, 7643 / 5000000, 101907 / 50000000, 33969 / 12500000, 362337 / 100000000, 120779 / 25000000, 128831 / 20000000, 429437 / 50000000, 389029 / 20000000, 3485031 / 100000000, 6894047 / 100000000, 7967039 / 50000000, 48533157 / 100000000],
        B' := 18973 / 25,
        cert := { m := 1517, r := 21 / 25, t := 6 }
      },
      closures := [
        ((3, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1432, r := 0, t := 1 }),
        ((8, 7), .pdd (264000000) { m := 1520, r := 3 / 10, t := 2 } 761 32 265 10000),
        ((8, 8), .pdd (45400000) { m := 1520, r := 0, t := 1 } 761 0 0 1),
        ((8, 9), .pdd (12200000) { m := 1520, r := 0, t := 1 } 761 0 0 1),
        ((8, 10), .pdd (4370000) { m := 1520, r := 0, t := 1 } 761 0 0 1),
        ((10, 6), .pdd (13000000000) { m := 1520, r := 0, t := 1 } 761 4 21 100),
        ((10, 7), .pdd (1100000000) { m := 1520, r := 0, t := 1 } 761 0 0 1),
        ((10, 8), .pdd (188000000) { m := 1520, r := 0, t := 1 } 761 0 0 1)
      ]
    },
    {
      lamPrev := 7274200000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 19 / 2000, 29 / 2000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 127 / 2000, 161 / 2000, 161 / 2000, 12 / 133, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [3599 / 100000000, 2031 / 6250000, 9599 / 20000000, 85829 / 100000000, 114439 / 100000000, 76293 / 50000000, 25431 / 12500000, 8477 / 3125000, 180843 / 50000000, 482249 / 100000000, 642999 / 100000000, 857333 / 100000000, 389029 / 20000000, 3485031 / 100000000, 6894047 / 100000000, 7967039 / 50000000, 48533157 / 100000000],
        B' := 18937 / 25,
        cert := { m := 1514, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1432, r := 0, t := 1 }),
        ((8, 7), .pdd (216000000) { m := 1517, r := 4 / 5, t := 4 } 759 1 8 100),
        ((8, 8), .pdd (37900000) { m := 1517, r := 0, t := 1 } 759 0 0 1),
        ((8, 9), .pdd (10300000) { m := 1517, r := 0, t := 1 } 759 0 0 1),
        ((8, 10), .pdd (3740000) { m := 1517, r := 0, t := 1 } 759 0 0 1)
      ]
    },
    {
      lamPrev := 6198200000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 19 / 2000, 3 / 200, 11 / 500, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 127 / 2000, 161 / 2000, 161 / 2000, 12 / 133, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [3599 / 100000000, 2031 / 6250000, 26947 / 50000000, 85669 / 100000000, 57113 / 50000000, 76151 / 50000000, 20307 / 10000000, 6769 / 2500000, 180507 / 50000000, 60169 / 12500000, 641803 / 100000000, 427869 / 50000000, 389029 / 20000000, 3485031 / 100000000, 6894047 / 100000000, 7967039 / 50000000, 48533157 / 100000000],
        B' := 75659 / 100,
        cert := { m := 1513, r := 9 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 11), .pdd (87100) { m := 1514, r := 9 / 10, t := 2 } 758 2 26 100),
        ((4, 12), .pdd (45500) { m := 1514, r := 0, t := 1 } 758 0 0 1),
        ((4, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1432, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 5613100000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 19 / 2000, 31 / 2000, 9 / 400, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 127 / 2000, 161 / 2000, 161 / 2000, 12 / 133, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [4899 / 100000000, 7799 / 25000000, 29997 / 50000000, 334 / 390625, 57003 / 50000000, 19001 / 12500000, 101339 / 50000000, 135119 / 50000000, 180159 / 50000000, 19217 / 4000000, 640567 / 100000000, 85409 / 10000000, 389029 / 20000000, 3485031 / 100000000, 6894047 / 100000000, 7967039 / 50000000, 48533157 / 100000000],
        B' := 75337 / 100,
        cert := { m := 1506, r := 37 / 50, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 11), .pdd (79600) { m := 1513, r := 0, t := 1 } 757 1 4 10),
        ((4, 12), .pdd (41800) { m := 1513, r := 0, t := 1 } 757 0 0 1),
        ((4, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1432, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 3926300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 19 / 2000, 17 / 1000, 49 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 133 / 2000, 161 / 2000, 161 / 2000, 12 / 125, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [639 / 10000000, 2969 / 10000000, 1383 / 2000000, 461 / 500000, 6147 / 5000000, 2049 / 1250000, 683 / 312500, 14571 / 5000000, 38857 / 10000000, 5181 / 1000000, 1727 / 250000, 109419 / 10000000, 9469 / 625000, 348503 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 74473 / 100,
        cert := { m := 1489, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 11), .pdd (57300) { m := 1506, r := 7 / 10, t := 4 } 754 32 196 10000),
        ((4, 12), .pdd (30700) { m := 1506, r := 0, t := 1 } 754 0 0 1),
        ((4, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((9, 6), .pdd (3310000000) { m := 1506, r := 7 / 10, t := 2 } 754 4 157 1000),
        ((9, 7), .pdd (324000000) { m := 1506, r := 0, t := 1 } 754 0 0 1),
        ((9, 8), .pdd (61800000) { m := 1506, r := 0, t := 1 } 754 0 0 1),
        ((9, 9), .pdd (17900000) { m := 1506, r := 0, t := 1 } 754 0 0 1),
        ((12, 5), .pdd (785000000000) { m := 1506, r := 37 / 50, t := 4 } 754 64 98 10000),
        ((12, 6), .pdd (23700000000) { m := 1506, r := 0, t := 1 } 754 0 0 1)
      ]
    },
    {
      lamPrev := 1503700000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 11 / 1000, 17 / 1000, 27 / 1000, 37 / 1000, 99 / 2000, 7 / 125, 127 / 2000, 161 / 2000, 161 / 2000, 177 / 2000, 13 / 125, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [639 / 10000000, 4199 / 10000000, 6719 / 10000000, 5057 / 5000000, 6743 / 5000000, 8991 / 5000000, 23977 / 10000000, 3197 / 1000000, 42627 / 10000000, 14209 / 2500000, 37891 / 5000000, 101043 / 10000000, 33681 / 2500000, 348503 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 36849 / 50,
        cert := { m := 1473, r := 24 / 25, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1432, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 11), .pdd (28500) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((4, 12), .pdd (16100) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((4, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((5, 9), .pdd (306000) { m := 1489, r := 0, t := 1 } 745 1 2 10),
        ((5, 10), .pdd (127000) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((5, 11), .pdd (62700) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((5, 12), .pdd (35300) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((5, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((6, 8), .pdd (1840000) { m := 1489, r := 2 / 5, t := 2 } 745 1 27 100),
        ((6, 9), .pdd (588000) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((6, 10), .pdd (243000) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((6, 11), .pdd (120000) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((6, 12), .pdd (67700) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((7, 7), .pdd (20400000) { m := 1489, r := 2 / 5, t := 2 } 745 1 27 100),
        ((7, 8), .pdd (4460000) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((7, 9), .pdd (1430000) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((7, 10), .pdd (591000) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((7, 11), .pdd (292000) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((9, 6), .pdd (590000000) { m := 1489, r := 2 / 5, t := 2 } 745 1 27 100),
        ((9, 7), .pdd (69500000) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((9, 8), .pdd (15200000) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((9, 9), .pdd (4860000) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((11, 5), .pdd (91500000000) { m := 1489, r := 2 / 5, t := 2 } 745 1 27 100),
        ((11, 6), .pdd (3660000000) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((11, 7), .pdd (432000000) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((12, 5), .pdd (138000000000) { m := 1489, r := 0, t := 1 } 745 0 0 1),
        ((12, 6), .pdd (5520000000) { m := 1489, r := 0, t := 1 } 745 0 0 1)
      ]
    },
    {
      lamPrev := 635330000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 13 / 1000, 17 / 1000, 7 / 250, 41 / 1000, 51 / 1000, 1 / 16, 67 / 1000, 161 / 2000, 161 / 2000, 13 / 125, 13 / 125, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [999 / 10000000, 1131 / 2500000, 6033 / 10000000, 5057 / 5000000, 6743 / 5000000, 8991 / 5000000, 23977 / 10000000, 3197 / 1000000, 42627 / 10000000, 14209 / 2500000, 37891 / 5000000, 101043 / 10000000, 33681 / 2500000, 348503 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 36663 / 50,
        cert := { m := 1466, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1432, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1432, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1432, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 10), .pdd (31300) { m := 1473, r := 9 / 10, t := 4 } 737 1 2 100),
        ((4, 11), .pdd (16400) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((4, 12), .pdd (9660) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((4, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((5, 9), .pdd (136000) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((5, 10), .pdd (60500) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((5, 11), .pdd (31600) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((5, 12), .pdd (18700) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((5, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((6, 8), .pdd (840000) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((6, 9), .pdd (294000) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((6, 10), .pdd (131000) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((6, 11), .pdd (68300) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((6, 12), .pdd (40200) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((7, 7), .pdd (6750000) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((7, 8), .pdd (1660000) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((7, 9), .pdd (582000) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((7, 10), .pdd (258000) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((7, 11), .pdd (135000) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((8, 6), .pdd (124000000) { m := 1473, r := 24 / 25, t := 4 } 737 0 0 1),
        ((8, 7), .pdd (17300000) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((8, 8), .pdd (4250000) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((8, 9), .pdd (1490000) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((8, 10), .pdd (660000) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((11, 5), .pdd (14000000000) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((11, 6), .pdd (719000000) { m := 1473, r := 0, t := 1 } 737 0 0 1),
        ((11, 7), .pdd (100000000) { m := 1473, r := 0, t := 1 } 737 0 0 1)
      ]
    },
    {
      lamPrev := 420080000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 13 / 1000, 9 / 500, 31 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000, 161 / 2000, 87 / 1000, 13 / 125, 13 / 125, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [1439 / 10000000, 617 / 1250000, 3291 / 5000000, 5043 / 5000000, 13449 / 10000000, 4483 / 2500000, 2391 / 1000000, 31881 / 10000000, 42509 / 10000000, 56679 / 10000000, 75573 / 10000000, 25191 / 2500000, 134353 / 10000000, 348503 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 14573 / 20,
        cert := { m := 1457, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1432, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 12), .pdd (3430) { m := 1466, r := 1 / 2, t := 2 } 734 4 18 100),
        ((3, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 10), .pdd (20800) { m := 1466, r := 1 / 2, t := 2 } 734 8 92 1000),
        ((4, 11), .pdd (11200) { m := 1466, r := 0, t := 1 } 734 0 0 1),
        ((4, 12), .pdd (6730) { m := 1466, r := 0, t := 1 } 734 0 0 1),
        ((4, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((8, 6), .pdd (59500000) { m := 1466, r := 1 / 2, t := 2 } 734 4 185 1000),
        ((8, 7), .pdd (8990000) { m := 1466, r := 0, t := 1 } 734 0 0 1),
        ((8, 8), .pdd (2340000) { m := 1466, r := 0, t := 1 } 734 0 0 1),
        ((8, 9), .pdd (857000) { m := 1466, r := 0, t := 1 } 734 0 0 1),
        ((8, 10), .pdd (393000) { m := 1466, r := 0, t := 1 } 734 0 0 1),
        ((10, 5), .pdd (5160000000) { m := 1466, r := 1 / 2, t := 4 } 734 16 462 10000),
        ((10, 6), .pdd (300000000) { m := 1466, r := 0, t := 1 } 734 0 0 1),
        ((10, 7), .pdd (45300000) { m := 1466, r := 0, t := 1 } 734 0 0 1),
        ((10, 8), .pdd (11800000) { m := 1466, r := 0, t := 1 } 734 0 0 1)
      ]
    },
    {
      lamPrev := 251880000000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 13 / 1000, 41 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000, 161 / 2000, 39 / 400, 13 / 125, 13 / 125, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [1689 / 10000000, 5069 / 10000000, 943 / 1250000, 10059 / 10000000, 13413 / 10000000, 3577 / 2000000, 23847 / 10000000, 31797 / 10000000, 10599 / 2500000, 56529 / 10000000, 18843 / 2500000, 100497 / 10000000, 33499 / 2500000, 348503 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 36299 / 50,
        cert := { m := 1451, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1432, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 12), .pdd (2270) { m := 1457, r := 0, t := 1 } 729 1 3 10),
        ((3, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 10), .pdd (13600) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((4, 11), .pdd (7580) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((4, 12), .pdd (4690) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((4, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((10, 5), .pdd (1640000000) { m := 1457, r := 3 / 10, t := 2 } 729 2 17 100),
        ((10, 6), .pdd (111000000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((10, 7), .pdd (18500000) { m := 1457, r := 0, t := 1 } 729 0 0 1),
        ((10, 8), .pdd (5170000) { m := 1457, r := 0, t := 1 } 729 0 0 1)
      ]
    },
    {
      lamPrev := 187230000000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 13 / 1000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 161 / 2000, 393 / 4000, 13 / 125, 13 / 125, 119 / 1000, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [1689 / 10000000, 5069 / 10000000, 257 / 312500, 5483 / 5000000, 7311 / 5000000, 19497 / 10000000, 25997 / 10000000, 34663 / 10000000, 23109 / 5000000, 493 / 80000, 82167 / 10000000, 27389 / 2500000, 5843 / 400000, 302227 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 17968 / 25,
        cert := { m := 1437, r := 11 / 25, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (1850) { m := 1451, r := 0, t := 1 } 726 0 0 1),
        ((3, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1432, r := 0, t := 1 }),
        ((5, 8), .pdd (128000) { m := 1451, r := 9 / 10, t := 2 } 726 0 0 1),
        ((5, 9), .pdd (50800) { m := 1451, r := 0, t := 1 } 726 0 0 1),
        ((5, 10), .pdd (24900) { m := 1451, r := 0, t := 1 } 726 0 0 1),
        ((5, 11), .pdd (14100) { m := 1451, r := 0, t := 1 } 726 0 0 1),
        ((5, 12), .pdd (8870) { m := 1451, r := 0, t := 1 } 726 0 0 1),
        ((5, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((6, 7), .pdd (975000) { m := 1451, r := 0, t := 1 } 726 0 0 1),
        ((6, 8), .pdd (284000) { m := 1451, r := 0, t := 1 } 726 0 0 1),
        ((6, 9), .pdd (113000) { m := 1451, r := 0, t := 1 } 726 0 0 1),
        ((6, 10), .pdd (55500) { m := 1451, r := 0, t := 1 } 726 0 0 1),
        ((6, 11), .pdd (31400) { m := 1451, r := 0, t := 1 } 726 0 0 1),
        ((6, 12), .pdd (19800) { m := 1451, r := 0, t := 1 } 726 0 0 1),
        ((10, 5), .pdd (1030000000) { m := 1451, r := 0, t := 1 } 726 0 0 1),
        ((10, 6), .pdd (76100000) { m := 1451, r := 0, t := 1 } 726 0 0 1),
        ((10, 7), .pdd (13500000) { m := 1451, r := 0, t := 1 } 726 0 0 1),
        ((10, 8), .pdd (3930000) { m := 1451, r := 0, t := 1 } 726 0 0 1),
        ((13, 4), .pdd (794000000000) { m := 1451, r := 9 / 10, t := 4 } 726 0 0 1),
        ((13, 5), .pdd (10100000000) { m := 1451, r := 0, t := 1 } 726 0 0 1)
      ]
    },
    {
      lamPrev := 83542000000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 13 / 1000, 43 / 2000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 13 / 125, 23 / 200, 279 / 2000, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [1689 / 10000000, 5069 / 10000000, 2349 / 2500000, 12529 / 10000000, 8353 / 5000000, 891 / 400000, 297 / 100000, 39601 / 10000000, 26401 / 5000000, 70403 / 10000000, 93871 / 10000000, 62581 / 5000000, 166883 / 10000000, 222511 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 70829 / 100,
        cert := { m := 1416, r := 29 / 50, t := 4 }
      },
      closures := [
        ((4, 9), .pdd (12100) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((4, 10), .pdd (6320) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((4, 11), .pdd (3770) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((4, 12), .pdd (2480) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((4, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((9, 5), .pdd (181000000) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((9, 6), .pdd (16900000) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((9, 7), .pdd (3500000) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((9, 8), .pdd (1140000) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((9, 9), .pdd (495000) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((12, 4), .pdd (70100000000) { m := 1437, r := 2 / 5, t := 2 } 719 2 14 100),
        ((12, 5), .pdd (1320000000) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((12, 6), .pdd (123000000) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((13, 4), .pdd (79900000000) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((13, 5), .pdd (1500000000) { m := 1437, r := 0, t := 1 } 719 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m0_r0_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid0_eighteen_W_P none caps_18_w9_1 chain_18_P_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_eighteen_W_P_m0
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_eighteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 18 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_eighteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_eighteen_W_P primes_eighteen_W_P
    647 1 3 100 modulus_eighteen_W_P primes_eighteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_eighteen_W_P.toFinset, q) = NQ_eighteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_eighteen_W_P_eq.symm)
  have hdvd : 232792560 * NQ_eighteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_18_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 18) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_eighteen_W_P) (Q := primes_eighteen_W_P.toFinset) (facs := facsBase18)
    (tab := GcdShiftGen.dmaxTable 18) (Mn := StagedCells.sharpM_18)
    (B_mid := B_mid0_eighteen_W_P) (H0 := 1739) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_18_ok hdvd GcdShiftGen.checkDmaxTable_18_ok sharpM_18_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_18_w9_1 chain_18_P_m0_r0
    rfl (by norm_num [chain_18_P_m0_r0]) rfl (by norm_num [chain_18_P_m0_r0])
    (fun k₀ hmax => h0_shape_eighteen_1739 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_18_P_m0_r0, caps_18_w9_1] using rppAllOKWRat_of_checkRatCapsNat caps_18_w9_1_ok j hj1 hjle R hR0
        (by simpa [caps_18_w9_1] using hRle) (by simpa [caps_18_w9_1] using hcap_ne) s hs)
    chain_18_P_m0_r0_ok

def B_mid1_eighteen_W_P : ℚ := 714

def chain_18_P_m1_r0 : WIntervalChainRat := {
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
        Rs := [1 / 342, 13 / 2000, 13 / 1000, 17 / 1000, 27 / 1000, 33 / 1000, 41 / 1000, 51 / 1000, 59 / 1000, 127 / 2000, 149 / 2000, 12 / 133, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [3419 / 100000000, 6739 / 50000000, 8459 / 20000000, 28197 / 50000000, 108049 / 100000000, 72033 / 50000000, 192089 / 100000000, 256119 / 100000000, 341493 / 100000000, 18213 / 4000000, 607139 / 100000000, 1036057 / 100000000, 389029 / 20000000, 3485031 / 100000000, 6894047 / 100000000, 7967039 / 50000000, 48533157 / 100000000],
        B' := 7727 / 10,
        cert := { m := 1545, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((5, 11), .pdd (1430) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 12), .pdd (1180) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((6, 10), .pdd (4770) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 11), .pdd (3720) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 12), .pdd (3050) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 9), .pdd (14700) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 10), .pdd (10600) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 11), .pdd (8280) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 8), .pdd (44000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 9), .pdd (28700) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 10), .pdd (20800) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 7), .pdd (172000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 8), .pdd (95000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 9), .pdd (61900) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 7), .pdd (440000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 8), .pdd (243000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((11, 6), .pdd (1860000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((11, 7), .pdd (779000) { m := 1432, r := 0, t := 1 } 716 0 0 1)
      ]
    },
    {
      lamPrev := 33609000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 13 / 1000, 43 / 2000, 61 / 2000, 41 / 1000, 51 / 1000, 113 / 2000, 127 / 2000, 19 / 250, 161 / 2000, 12 / 133, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [3419 / 100000000, 13751 / 50000000, 3667 / 10000000, 21569 / 25000000, 23007 / 20000000, 7669 / 5000000, 204507 / 100000000, 68169 / 25000000, 22723 / 6250000, 242379 / 50000000, 80793 / 12500000, 26931 / 3125000, 389029 / 20000000, 3485031 / 100000000, 6894047 / 100000000, 7967039 / 50000000, 48533157 / 100000000],
        B' := 15229 / 20,
        cert := { m := 1522, r := 9 / 10, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1428, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 12), .pdd (776) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((5, 10), .pdd (3070) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 11), .pdd (2240) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 12), .pdd (1740) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((6, 9), .pdd (9340) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 10), .pdd (6240) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 11), .pdd (4550) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 12), .pdd (3530) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 8), .pdd (32600) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 9), .pdd (19200) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 10), .pdd (12800) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 11), .pdd (9370) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 7), .pdd (168000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 8), .pdd (81700) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 9), .pdd (48200) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 10), .pdd (32200) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 7), .pdd (384000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 8), .pdd (186000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 9), .pdd (110000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 6), .pdd (1870000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 7), .pdd (659000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 8), .pdd (320000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((11, 6), .pdd (4620000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((11, 7), .pdd (1630000) { m := 1432, r := 0, t := 1 } 716 0 0 1)
      ]
    },
    {
      lamPrev := 9629600000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 19 / 2000, 13 / 1000, 11 / 500, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 131 / 2000, 161 / 2000, 161 / 2000, 49 / 500, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [3419 / 100000000, 13751 / 50000000, 3667 / 10000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 223649 / 20000000, 745497 / 50000000, 3485031 / 100000000, 6894047 / 100000000, 7967039 / 50000000, 48533157 / 100000000],
        B' := 37781 / 50,
        cert := { m := 1511, r := 6 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1428, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 11), .pdd (1390) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 12), .pdd (1040) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((5, 10), .pdd (3970) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 11), .pdd (2790) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 12), .pdd (2100) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((8, 7), .pdd (213000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 8), .pdd (96400) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 9), .pdd (53800) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 10), .pdd (34400) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 6), .pdd (1900000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 7), .pdd (611000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 8), .pdd (276000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 9), .pdd (154000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 6), .pdd (2950000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 7), .pdd (946000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 8), .pdd (428000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((12, 5), .pdd (69000000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((12, 6), .pdd (11900000) { m := 1432, r := 0, t := 1 } 716 0 0 1)
      ]
    },
    {
      lamPrev := 5042100000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 19 / 2000, 3 / 200, 1 / 40, 33 / 1000, 43 / 1000, 51 / 1000, 127 / 2000, 147 / 2000, 161 / 2000, 83 / 1000, 13 / 125, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [3599 / 100000000, 2031 / 6250000, 26947 / 50000000, 49419 / 50000000, 26357 / 20000000, 87857 / 50000000, 117143 / 50000000, 156191 / 50000000, 41651 / 10000000, 555347 / 100000000, 740463 / 100000000, 52409 / 5000000, 698787 / 50000000, 3485031 / 100000000, 6894047 / 100000000, 7967039 / 50000000, 48533157 / 100000000],
        B' := 18686 / 25,
        cert := { m := 1494, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 11), .pdd (1390) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 12), .pdd (1030) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((6, 8), .pdd (30300) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 9), .pdd (16400) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 10), .pdd (10300) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 11), .pdd (7090) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 12), .pdd (5260) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 6), .pdd (1860000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 7), .pdd (569000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 8), .pdd (248000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 9), .pdd (134000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((11, 5), .pdd (68670000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((11, 6), .pdd (11100000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((11, 7), .pdd (3390000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((12, 5), .pdd (80800000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((12, 6), .pdd (13100000) { m := 1432, r := 0, t := 1 } 716 0 0 1)
      ]
    },
    {
      lamPrev := 2031800000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 19 / 2000, 17 / 1000, 27 / 1000, 19 / 500, 51 / 1000, 117 / 2000, 127 / 2000, 161 / 2000, 161 / 2000, 12 / 125, 13 / 125, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [639 / 10000000, 2969 / 10000000, 7591 / 10000000, 5061 / 5000000, 1687 / 1250000, 3599 / 2000000, 11997 / 5000000, 3999 / 1250000, 1333 / 312500, 91 / 16000, 37917 / 5000000, 101113 / 10000000, 67409 / 5000000, 348503 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 36947 / 50,
        cert := { m := 1477, r := 22 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 11), .pdd (1620) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 12), .pdd (1180) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((5, 9), .pdd (8350) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 10), .pdd (5060) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 11), .pdd (3400) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 12), .pdd (2470) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((6, 8), .pdd (30300) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 9), .pdd (15800) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 10), .pdd (9550) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 11), .pdd (6430) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 12), .pdd (4660) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 7), .pdd (170000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 8), .pdd (70400) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 9), .pdd (36700) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 10), .pdd (22200) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 11), .pdd (14900) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 6), .pdd (2250000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 7), .pdd (643000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 8), .pdd (266000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((9, 9), .pdd (139000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((11, 5), .pdd (69500000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((11, 6), .pdd (10200000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((11, 7), .pdd (2920000) { m := 1432, r := 0, t := 1 } 716 0 0 1)
      ]
    },
    {
      lamPrev := 789700000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 13 / 1000, 17 / 1000, 7 / 250, 41 / 1000, 51 / 1000, 1 / 16, 7 / 100, 161 / 2000, 169 / 2000, 13 / 125, 13 / 125, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [639 / 10000000, 4679 / 10000000, 6239 / 10000000, 5057 / 5000000, 6743 / 5000000, 8991 / 5000000, 23977 / 10000000, 3197 / 1000000, 42627 / 10000000, 14209 / 2500000, 37891 / 5000000, 101043 / 10000000, 33681 / 2500000, 348503 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 73667 / 100,
        cert := { m := 1473, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1428, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 10), .pdd (3090) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 11), .pdd (2020) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 12), .pdd (1430) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((5, 9), .pdd (10200) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 10), .pdd (5960) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 11), .pdd (3910) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 12), .pdd (2770) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((7, 7), .pdd (221000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 8), .pdd (86800) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 9), .pdd (43400) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 10), .pdd (25400) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((7, 11), .pdd (16700) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 6), .pdd (1880000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 7), .pdd (500000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 8), .pdd (196000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 9), .pdd (98200) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 10), .pdd (57600) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 5), .pdd (69500000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 6), .pdd (9250000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 7), .pdd (2460000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 8), .pdd (966000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((11, 5), .pdd (92700000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((11, 6), .pdd (12300000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((11, 7), .pdd (3280000) { m := 1432, r := 0, t := 1 } 716 0 0 1)
      ]
    },
    {
      lamPrev := 614020000000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 13 / 1000, 17 / 1000, 59 / 2000, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000, 161 / 2000, 177 / 2000, 13 / 125, 13 / 125, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [809 / 10000000, 2303 / 5000000, 3071 / 5000000, 5057 / 5000000, 6743 / 5000000, 8991 / 5000000, 23977 / 10000000, 3197 / 1000000, 42627 / 10000000, 14209 / 2500000, 37891 / 5000000, 101043 / 10000000, 33681 / 2500000, 348503 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 73483 / 100,
        cert := { m := 1469, r := 33 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1428, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 10), .pdd (3110) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 11), .pdd (2020) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 12), .pdd (1420) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((8, 6), .pdd (1890000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 7), .pdd (493000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 8), .pdd (191000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 9), .pdd (94500) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 10), .pdd (54900) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 5), .pdd (69200000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 6), .pdd (8980000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 7), .pdd (2340000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 8), .pdd (908000) { m := 1432, r := 0, t := 1 } 716 0 0 1)
      ]
    },
    {
      lamPrev := 500460000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 13 / 1000, 9 / 500, 31 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000, 161 / 2000, 23 / 250, 13 / 125, 13 / 125, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [999 / 10000000, 1281 / 2500000, 6833 / 10000000, 5043 / 5000000, 13449 / 10000000, 4483 / 2500000, 2391 / 1000000, 31881 / 10000000, 42509 / 10000000, 56679 / 10000000, 75573 / 10000000, 25191 / 2500000, 134353 / 10000000, 348503 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 36563 / 50,
        cert := { m := 1462, r := 13 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .dmax { m := 1428, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 12), .pdd (714) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((3, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 10), .pdd (3090) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 11), .pdd (2000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 12), .pdd (1400) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((10, 5), .pdd (68800000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 6), .pdd (8730000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 7), .pdd (2240000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 8), .pdd (859000) { m := 1432, r := 0, t := 1 } 716 0 0 1)
      ]
    },
    {
      lamPrev := 336670000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 13 / 1000, 1 / 50, 33 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000, 161 / 2000, 393 / 4000, 13 / 125, 13 / 125, 229 / 2000, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [1439 / 10000000, 5319 / 10000000, 7607 / 10000000, 10143 / 10000000, 3381 / 2500000, 18033 / 10000000, 4809 / 2000000, 1603 / 500000, 42747 / 10000000, 56997 / 10000000, 18999 / 2500000, 6333 / 625000, 27021 / 2000000, 344253 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 72629 / 100,
        cert := { m := 1452, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1428, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 12), .pdd (709) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((3, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 10), .pdd (3210) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 11), .pdd (2050) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 12), .pdd (1430) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((4, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((10, 5), .pdd (70100000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 6), .pdd (8540000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 7), .pdd (2130000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 8), .pdd (798000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((13, 4), .pdd (28700000000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((13, 5), .pdd (816000000) { m := 1432, r := 0, t := 1 } 716 0 0 1)
      ]
    },
    {
      lamPrev := 193600000000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 13 / 1000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 161 / 2000, 393 / 4000, 13 / 125, 13 / 125, 253 / 2000, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [1689 / 10000000, 5069 / 10000000, 8469 / 10000000, 2823 / 2500000, 15057 / 10000000, 20077 / 10000000, 2677 / 1000000, 17847 / 5000000, 5949 / 1250000, 1983 / 312500, 84609 / 10000000, 28203 / 2500000, 186863 / 10000000, 249151 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 71561 / 100,
        cert := { m := 1431, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1428, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 12), .pdd (760) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((3, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1428, r := 0, t := 1 }),
        ((5, 8), .pdd (32200) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 9), .pdd (15200) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 10), .pdd (8460) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 11), .pdd (5320) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 12), .pdd (3650) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((5, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((6, 7), .pdd (198000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 8), .pdd (71800) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 9), .pdd (33800) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 10), .pdd (18900) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 11), .pdd (11900) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((6, 12), .pdd (8130) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((13, 4), .pdd (28150000000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((13, 5), .pdd (735000000) { m := 1432, r := 0, t := 1 } 716 0 0 1)
      ]
    },
    {
      lamPrev := 59097000000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 13 / 1000, 3 / 125, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 13 / 125, 251 / 2000, 279 / 2000, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [1689 / 10000000, 5069 / 10000000, 2349 / 2500000, 12529 / 10000000, 8353 / 5000000, 891 / 400000, 297 / 100000, 39601 / 10000000, 26401 / 5000000, 70403 / 10000000, 93871 / 10000000, 62581 / 5000000, 166883 / 10000000, 222511 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 70829 / 100,
        cert := { m := 1416, r := 29 / 50, t := 4 }
      },
      closures := [
        ((3, 11), .pdd (1330) { m := 1431, r := 0, t := 1 } 716 1 3 10),
        ((3, 12), .pdd (892) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((3, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 9), .pdd (9390) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((4, 10), .pdd (5050) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((4, 11), .pdd (3080) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((4, 12), .pdd (2060) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((4, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((9, 5), .pdd (109000000) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((9, 6), .pdd (11300000) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((9, 7), .pdd (2500000) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((9, 8), .pdd (856000) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((9, 9), .pdd (384000) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((12, 4), .pdd (24800000000) { m := 1431, r := 1 / 5, t := 2 } 716 8 487 10000),
        ((12, 5), .pdd (551000000) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((12, 6), .pdd (56900000) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((13, 4), .pdd (40800000000) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((13, 5), .pdd (908000000) { m := 1431, r := 0, t := 1 } 716 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m1_r0_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid1_eighteen_W_P (some B_mid0_eighteen_W_P) caps_18_w9_1 chain_18_P_m1_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_eighteen_W_P_m1
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_eighteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 18 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_eighteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_eighteen_W_P primes_eighteen_W_P
    647 1 3 100 modulus_eighteen_W_P primes_eighteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_eighteen_W_P.toFinset, q) = NQ_eighteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_eighteen_W_P_eq.symm)
  have hdvd : 232792560 * NQ_eighteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_18_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 18) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_eighteen_W_P) (Q := primes_eighteen_W_P.toFinset) (facs := facsBase18)
    (tab := GcdShiftGen.dmaxTable 18) (Mn := StagedCells.sharpM_18)
    (B_mid := B_mid1_eighteen_W_P) (H0 := 1739) (B_prior := (some B_mid0_eighteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_18_ok hdvd GcdShiftGen.checkDmaxTable_18_ok sharpM_18_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_eighteen_W_P_m0 hprev hprime_divs v hv hprim) (by norm_num)
    caps_18_w9_1 chain_18_P_m1_r0
    rfl (by norm_num [chain_18_P_m1_r0]) rfl (by norm_num [chain_18_P_m1_r0])
    (fun k₀ hmax => h0_shape_eighteen_1739 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_18_P_m1_r0, caps_18_w9_1] using rppAllOKWRat_of_checkRatCapsNat caps_18_w9_1_ok j hj1 hjle R hR0
        (by simpa [caps_18_w9_1] using hRle) (by simpa [caps_18_w9_1] using hcap_ne) s hs)
    chain_18_P_m1_r0_ok

def B_mid2_eighteen_W_P : ℚ := 682

def chain_18_P_m2_i0_r4 : WIntervalChainRat := {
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
        Rs := [1 / 342, 2 / 323, 3 / 304, 9 / 500, 27 / 1000, 71 / 2000, 87 / 2000, 51 / 1000, 127 / 2000, 8 / 125, 161 / 2000, 12 / 133, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 2053 / 2500000, 54747 / 50000000, 145993 / 100000000, 97329 / 50000000, 32443 / 12500000, 346059 / 100000000, 115353 / 25000000, 693299 / 100000000, 924399 / 100000000, 389029 / 20000000],
        B' := 37857 / 50,
        cert := { m := 1514, r := 7 / 25, t := 4 }
      },
      closures := [
        ((4, 12), .pdd (608) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 13), .pdd (521) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((5, 11), .pdd (1620) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 12), .pdd (1310) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((6, 9), .pdd (6530) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 10), .pdd (4670) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 11), .pdd (3600) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 12), .pdd (2920) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 8), .pdd (22800) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 9), .pdd (14700) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 10), .pdd (10500) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 11), .pdd (8080) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 8), .pdd (51600) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 9), .pdd (33100) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 10), .pdd (23700) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 7), .pdd (163000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 8), .pdd (88300) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 9), .pdd (56700) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 6), .pdd (1247000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 7), .pdd (511000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 8), .pdd (277000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 6), .pdd (1690000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 7), .pdd (690000) { m := 1428, r := 0, t := 1 } 714 0 0 1)
      ]
    },
    {
      lamPrev := 1992200000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 13 / 1000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 127 / 2000, 161 / 2000, 161 / 2000, 93 / 1000, 13 / 114],
        ds := [3419 / 100000000, 6739 / 50000000, 25347 / 50000000, 91777 / 100000000, 12237 / 10000000, 163161 / 100000000, 54387 / 25000000, 18129 / 6250000, 6043 / 1562500, 51567 / 10000000, 687561 / 100000000, 916749 / 100000000, 870913 / 50000000],
        B' := 74329 / 100,
        cert := { m := 1486, r := 29 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 12), .pdd (816) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 13), .pdd (671) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((5, 10), .pdd (2840) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 11), .pdd (2060) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 12), .pdd (1590) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((6, 9), .pdd (9950) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 10), .pdd (6620) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 11), .pdd (4810) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 12), .pdd (3710) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 8), .pdd (34900) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 9), .pdd (20500) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 10), .pdd (13600) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 11), .pdd (9890) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 7), .pdd (131000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 8), .pdd (63100) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 9), .pdd (37000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 10), .pdd (24600) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 6), .pdd (1650000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 7), .pdd (580000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 8), .pdd (280000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((12, 5), .pdd (42400000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((12, 6), .pdd (8340000) { m := 1428, r := 0, t := 1 } 714 0 0 1)
      ]
    },
    {
      lamPrev := 427760000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 3 / 400, 31 / 2000, 27 / 1000, 7 / 200, 19 / 400, 11 / 200, 127 / 2000, 161 / 2000, 161 / 2000, 91 / 1000, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 9539 / 50000000, 9199 / 12500000, 12693 / 12500000, 4231 / 3125000, 180523 / 100000000, 120349 / 50000000, 320931 / 100000000, 427909 / 100000000, 285273 / 50000000, 95091 / 12500000, 31697 / 3125000, 676203 / 50000000],
        B' := 73089 / 100,
        cert := { m := 1461, r := 39 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 13), .pdd (348) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 11), .pdd (1190) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 12), .pdd (888) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 13), .pdd (708) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((5, 9), .pdd (6590) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 10), .pdd (4150) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 11), .pdd (2890) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 12), .pdd (2150) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((6, 8), .pdd (22800) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 9), .pdd (12500) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 10), .pdd (7890) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 11), .pdd (5480) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 12), .pdd (4080) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 7), .pdd (120160) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 8), .pdd (53200) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 9), .pdd (29100) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 10), .pdd (18400) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 11), .pdd (12800) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 6), .pdd (1250000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 7), .pdd (391000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 8), .pdd (173000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 9), .pdd (94800) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 5), .pdd (41700000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 6), .pdd (6980000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 7), .pdd (2180000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((12, 5), .pdd (69900000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((12, 6), .pdd (11700000) { m := 1428, r := 0, t := 1 } 714 0 0 1)
      ]
    },
    {
      lamPrev := 107910000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 19 / 2000, 17 / 1000, 57 / 2000, 41 / 1000, 51 / 1000, 1 / 16, 71 / 1000, 161 / 2000, 43 / 500, 13 / 125, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 8169 / 25000000, 75919 / 100000000, 50613 / 50000000, 134969 / 100000000, 179959 / 100000000, 119973 / 50000000, 319929 / 100000000, 426573 / 100000000, 113753 / 20000000, 379177 / 50000000, 1011139 / 100000000, 674093 / 50000000],
        B' := 14521 / 20,
        cert := { m := 1452, r := 1 / 10, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 13), .pdd (440) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 10), .pdd (2460) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 11), .pdd (1640) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 12), .pdd (1180) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((5, 9), .pdd (8090) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 10), .pdd (4860) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 11), .pdd (3250) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 12), .pdd (2340) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((6, 8), .pdd (33800) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 9), .pdd (17400) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 10), .pdd (10500) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 11), .pdd (7000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 12), .pdd (5050) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 7), .pdd (163000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 8), .pdd (66900) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 9), .pdd (34500) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 10), .pdd (20700) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 11), .pdd (13800) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 6), .pdd (1260000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 7), .pdd (355000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 8), .pdd (145000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 9), .pdd (75000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 10), .pdd (45100) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 5), .pdd (41800000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 6), .pdd (6060000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 7), .pdd (1710000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 8), .pdd (700000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 5), .pdd (59300000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 6), .pdd (8600000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 7), .pdd (2420000) { m := 1428, r := 0, t := 1 } 714 0 0 1)
      ]
    },
    {
      lamPrev := 63011000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 19 / 2000, 37 / 2000, 4 / 125, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000, 161 / 2000, 189 / 2000, 13 / 125, 13 / 125, 13 / 114],
        ds := [3599 / 100000000, 2031 / 6250000, 75919 / 100000000, 50613 / 50000000, 134969 / 100000000, 179959 / 100000000, 119973 / 50000000, 319929 / 100000000, 426573 / 100000000, 113753 / 20000000, 379177 / 50000000, 1011139 / 100000000, 674093 / 50000000],
        B' := 18141 / 25,
        cert := { m := 1451, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 12), .pdd (599) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((3, 13), .pdd (459) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 10), .pdd (2470) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 11), .pdd (1630) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 12), .pdd (1160) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((8, 6), .pdd (1530000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 7), .pdd (414000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 8), .pdd (165000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 9), .pdd (83000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 10), .pdd (49000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 5), .pdd (42200000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 6), .pdd (5780000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 7), .pdd (1570000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 8), .pdd (622000) { m := 1428, r := 0, t := 1 } 714 0 0 1)
      ]
    },
    {
      lamPrev := 60192000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 19 / 2000, 37 / 2000, 13 / 400, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000, 161 / 2000, 191 / 2000, 13 / 125, 13 / 125, 13 / 114],
        ds := [4899 / 100000000, 7799 / 25000000, 75919 / 100000000, 50613 / 50000000, 134969 / 100000000, 179959 / 100000000, 119973 / 50000000, 319929 / 100000000, 426573 / 100000000, 113753 / 20000000, 379177 / 50000000, 1011139 / 100000000, 674093 / 50000000],
        B' := 72323 / 100,
        cert := { m := 1446, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 10), .pdd (2460) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 11), .pdd (1610) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 12), .pdd (1150) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((10, 5), .pdd (41900000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 6), .pdd (5710000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 7), .pdd (1540000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 8), .pdd (610000) { m := 1428, r := 0, t := 1 } 714 0 0 1)
      ]
    },
    {
      lamPrev := 46062000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 19 / 2000, 1 / 50, 33 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000, 161 / 2000, 393 / 4000, 13 / 125, 13 / 125, 117 / 1000],
        ds := [639 / 10000000, 2969 / 10000000, 7993 / 10000000, 5329 / 5000000, 14211 / 10000000, 18949 / 10000000, 12633 / 5000000, 33689 / 10000000, 44919 / 10000000, 14973 / 2500000, 79857 / 10000000, 106477 / 10000000, 14197 / 1000000],
        B' := 35809 / 50,
        cert := { m := 1432, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 12), .pdd (599) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((3, 13), .pdd (456) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 10), .pdd (2610) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 11), .pdd (1700) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 12), .pdd (1200) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((10, 5), .pdd (44900000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 6), .pdd (5950000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 7), .pdd (1570000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 8), .pdd (614000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((13, 4), .pdd (14500000000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((13, 5), .pdd (473000000) { m := 1428, r := 0, t := 1 } 714 0 0 1)
      ]
    },
    {
      lamPrev := 21030000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 19 / 2000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 13 / 125, 213 / 2000, 67 / 500],
        ds := [639 / 10000000, 2969 / 10000000, 179 / 200000, 5967 / 5000000, 15913 / 10000000, 10609 / 5000000, 28291 / 10000000, 18861 / 5000000, 6287 / 1250000, 33531 / 5000000, 11177 / 1250000, 59611 / 5000000, 264523 / 10000000],
        B' := 3502 / 5,
        cert := { m := 1400, r := 4 / 5, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (682) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((3, 13), .pdd (511) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((5, 8), .pdd (27200) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 9), .pdd (13100) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 10), .pdd (7410) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 11), .pdd (4720) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 12), .pdd (3270) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((6, 7), .pdd (162000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 8), .pdd (60600) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 9), .pdd (29100) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 10), .pdd (16500) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 11), .pdd (10500) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 12), .pdd (7300) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 5), .pdd (42000000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 6), .pdd (5130000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 7), .pdd (1280000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 8), .pdd (477000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 9), .pdd (229000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((12, 4), .pdd (14600000000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((12, 5), .pdd (422000000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((12, 6), .pdd (51500000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((13, 4), .pdd (14500000000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((13, 5), .pdd (418000000) { m := 1428, r := 0, t := 1 } 714 0 0 1)
      ]
    },
    {
      lamPrev := 3643000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 13 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000, 13 / 100, 279 / 2000],
        ds := [1209 / 10000000, 5549 / 10000000, 567 / 500000, 15121 / 10000000, 10081 / 5000000, 26883 / 10000000, 8961 / 2500000, 2987 / 625000, 63723 / 10000000, 21241 / 2500000, 56643 / 5000000, 151049 / 10000000, 201399 / 10000000],
        B' := 67019 / 100,
        cert := { m := 1340, r := 19 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 11), .pdd (360) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((3, 12), .pdd (269) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((3, 13), .pdd (215) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 9), .pdd (2020) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((4, 10), .pdd (1280) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((4, 11), .pdd (897) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((4, 12), .pdd (670) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((4, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((11, 4), .pdd (265000000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((11, 5), .pdd (15400000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((11, 6), .pdd (2860000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((11, 7), .pdd (939000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((12, 4), .pdd (401000000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((12, 5), .pdd (23300000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((12, 6), .pdd (4320000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((13, 4), .pdd (766000000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((13, 5), .pdd (44500000) { m := 1400, r := 0, t := 1 } 701 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m2_i0_r4_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid2_eighteen_W_P (some B_mid1_eighteen_W_P) caps_18_w9_1 chain_18_P_m2_i0_r4 = true := by
  decide +kernel

def chain_18_P_m2_i0_r5 : WIntervalChainRat := {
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
        Rs := [1 / 342, 13 / 2000, 3 / 250, 43 / 2000, 7 / 250, 1 / 25, 97 / 2000, 13 / 250, 127 / 2000, 141 / 2000, 161 / 2000, 12 / 133],
        ds := [3419 / 100000000, 6739 / 50000000, 8139 / 20000000, 43273 / 50000000, 23079 / 20000000, 153861 / 100000000, 51287 / 25000000, 273531 / 100000000, 91177 / 25000000, 243139 / 50000000, 648371 / 100000000, 172899 / 20000000],
        B' := 7411 / 10,
        cert := { m := 1482, r := 1 / 5, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 14), .pdd (1107 / 5) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 12), .pdd (601) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 13), .pdd (527) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((5, 10), .pdd (2450) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 11), .pdd (1850) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 12), .pdd (1560) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((6, 9), .pdd (6460) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 10), .pdd (4510) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 11), .pdd (3410) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 12), .pdd (2880) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 8), .pdd (22900) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 9), .pdd (14300) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 10), .pdd (9970) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 11), .pdd (7530) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 7), .pdd (123000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 8), .pdd (64100) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 9), .pdd (39900) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 10), .pdd (27900) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 7), .pdd (222000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 8), .pdd (116000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 9), .pdd (72000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 6), .pdd (1270000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 7), .pdd (496000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 8), .pdd (258000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 6), .pdd (2420000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 7), .pdd (940000) { m := 1428, r := 0, t := 1 } 714 0 0 1)
      ]
    },
    {
      lamPrev := 267210000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 17 / 2000, 17 / 1000, 27 / 1000, 71 / 2000, 6 / 125, 11 / 200, 127 / 2000, 161 / 2000, 161 / 2000, 183 / 2000, 13 / 125],
        ds := [3419 / 100000000, 25477 / 100000000, 85473 / 100000000, 28491 / 25000000, 151953 / 100000000, 40521 / 20000000, 13507 / 5000000, 360187 / 100000000, 1921 / 400000, 320167 / 50000000, 853779 / 100000000, 1138373 / 100000000],
        B' := 3532 / 5,
        cert := { m := 1412, r := 4 / 5, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 13), .pdd (350) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 11), .pdd (1210) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 12), .pdd (952) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((5, 9), .pdd (6540) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 10), .pdd (4110) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 11), .pdd (2860) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 12), .pdd (2250) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((6, 8), .pdd (22800) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 9), .pdd (12400) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 10), .pdd (7840) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 11), .pdd (5440) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 12), .pdd (4280) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 7), .pdd (123000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 8), .pdd (54200) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 9), .pdd (29600) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 10), .pdd (18700) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 11), .pdd (12900) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 7), .pdd (267000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 8), .pdd (118000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 9), .pdd (64400) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 10), .pdd (40600) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 6), .pdd (1280000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 7), .pdd (399000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 8), .pdd (176000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 9), .pdd (96400) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 6), .pdd (3800000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 7), .pdd (1180000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 8), .pdd (523000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 5), .pdd (42100000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 6), .pdd (7010000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 7), .pdd (2180000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((12, 5), .pdd (72000000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((12, 6), .pdd (12000000) { m := 1428, r := 0, t := 1 } 714 0 0 1)
      ]
    },
    {
      lamPrev := 5653800000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 1 / 80, 49 / 2000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 13 / 125, 13 / 100],
        ds := [809 / 10000000, 5439 / 10000000, 2307 / 2000000, 15381 / 10000000, 5127 / 2500000, 5469 / 2000000, 36461 / 10000000, 9723 / 2000000, 64821 / 10000000, 86429 / 10000000, 115239 / 10000000, 48667 / 2000000],
        B' := 6607 / 10,
        cert := { m := 1321, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 14), .pdd (124) { m := 1412, r := 4 / 5, t := 4 } 707 2 3 10),
        ((2, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 11), .pdd (531) { m := 1412, r := 4 / 5, t := 2 } 707 1 6 10),
        ((3, 12), .pdd (406) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((3, 13), .pdd (328) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 9), .pdd (3070) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 10), .pdd (1860) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 11), .pdd (1250) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 12), .pdd (959) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((5, 8), .pdd (13700) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((5, 9), .pdd (7160) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((5, 10), .pdd (4340) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((5, 11), .pdd (2920) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((5, 12), .pdd (2240) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((5, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((6, 7), .pdd (72700) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((6, 8), .pdd (30500) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((6, 9), .pdd (16000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((6, 10), .pdd (9680) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((6, 11), .pdd (6510) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((6, 12), .pdd (4990) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((7, 7), .pdd (153000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((7, 8), .pdd (64000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((7, 9), .pdd (33500) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((7, 10), .pdd (20300) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((7, 11), .pdd (13700) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((8, 6), .pdd (1040000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((8, 7), .pdd (304000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((8, 8), .pdd (128000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((8, 9), .pdd (66800) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((8, 10), .pdd (40500) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((9, 5), .pdd (12600000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((9, 6), .pdd (1960000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((9, 7), .pdd (573000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((9, 8), .pdd (240000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((9, 9), .pdd (126000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((10, 5), .pdd (22000000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((10, 6), .pdd (3430000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((10, 7), .pdd (1000000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((10, 8), .pdd (421000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((11, 5), .pdd (49800000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((11, 6), .pdd (7750000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((11, 7), .pdd (2270000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((12, 4), .pdd (1260000000) { m := 1412, r := 0, t := 1 } 707 1 6 10),
        ((12, 5), .pdd (54700000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((12, 6), .pdd (8510000) { m := 1412, r := 0, t := 1 } 707 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m2_i0_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid2_eighteen_W_P (some B_mid1_eighteen_W_P) caps_18_w9_1 chain_18_P_m2_i0_r5 = true := by
  decide +kernel

def chain_18_P_m2_i0_r6 : WIntervalChainRat := {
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
        Rs := [1 / 342, 13 / 2000, 13 / 1000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 127 / 2000, 161 / 2000, 161 / 2000],
        ds := [3419 / 100000000, 6739 / 50000000, 25347 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000],
        B' := 7183 / 10,
        cert := { m := 1436, r := 3 / 5, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 12), .pdd (910) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((5, 10), .pdd (2820) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 11), .pdd (2180) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 12), .pdd (1780) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((6, 9), .pdd (9340) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 10), .pdd (6570) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 11), .pdd (5080) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 12), .pdd (4140) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 8), .pdd (32500) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 9), .pdd (19200) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 10), .pdd (13500) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 11), .pdd (10500) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 7), .pdd (121000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 8), .pdd (58800) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 9), .pdd (34700) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 10), .pdd (24400) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 7), .pdd (381000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 8), .pdd (186000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 9), .pdd (110000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 6), .pdd (1500000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 7), .pdd (535000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 8), .pdd (261000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 6), .pdd (4540000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 7), .pdd (1610000) { m := 1428, r := 0, t := 1 } 714 0 0 1)
      ]
    },
    {
      lamPrev := 16832000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 19 / 2000, 43 / 2000, 33 / 1000, 83 / 2000, 21 / 400, 1 / 16, 293 / 4000, 161 / 2000, 393 / 4000, 13 / 125],
        ds := [639 / 10000000, 2969 / 10000000, 11607 / 10000000, 15477 / 10000000, 5159 / 2500000, 5503 / 2000000, 36687 / 10000000, 48917 / 10000000, 65223 / 10000000, 21741 / 2500000, 115953 / 10000000],
        B' := 6619 / 10,
        cert := { m := 1323, r := 4 / 5, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 12), .pdd (678) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((3, 13), .pdd (530) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 10), .pdd (2890) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 11), .pdd (1990) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 12), .pdd (1470) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((5, 8), .pdd (22900) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 9), .pdd (11300) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 10), .pdd (6880) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 11), .pdd (4730) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 12), .pdd (3500) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((6, 7), .pdd (123000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 8), .pdd (47400) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 9), .pdd (23400) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 10), .pdd (14300) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 11), .pdd (9800) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 12), .pdd (7250) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 7), .pdd (258000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 8), .pdd (99700) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 9), .pdd (49200) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 10), .pdd (30000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 11), .pdd (20600) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 6), .pdd (1970000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 7), .pdd (513000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 8), .pdd (199000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 9), .pdd (98100) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 10), .pdd (59700) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 6), .pdd (4390000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 7), .pdd (1150000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 8), .pdd (443000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 9), .pdd (219000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 5), .pdd (49700000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 6), .pdd (6480000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 7), .pdd (1690000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 8), .pdd (655000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 5), .pdd (112000000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 6), .pdd (14600000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((11, 7), .pdd (3820000) { m := 1428, r := 0, t := 1 } 714 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m2_i0_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid2_eighteen_W_P (some B_mid1_eighteen_W_P) caps_18_w9_1 chain_18_P_m2_i0_r6 = true := by
  decide +kernel

def chain_18_P_m2_i0_r7 : WIntervalChainRat := {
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
        Rs := [1 / 342, 19 / 2000, 17 / 1000, 27 / 1000, 37 / 1000, 6 / 125, 109 / 2000, 127 / 2000, 159 / 2000, 161 / 2000],
        ds := [3419 / 100000000, 8169 / 25000000, 19873 / 25000000, 7947 / 6250000, 2649 / 1562500, 883 / 390625, 150699 / 50000000, 80373 / 20000000, 26791 / 5000000, 714427 / 100000000],
        B' := 66997 / 100,
        cert := { m := 1339, r := 47 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 13), .pdd (412) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 11), .pdd (1460) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 12), .pdd (1130) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((5, 9), .pdd (6600) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 10), .pdd (4400) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 11), .pdd (3210) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 12), .pdd (2490) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((6, 8), .pdd (23000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 9), .pdd (13500) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 10), .pdd (9010) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 11), .pdd (6570) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 12), .pdd (5100) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 7), .pdd (120160) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 8), .pdd (56100) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 9), .pdd (32900) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 10), .pdd (21900) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 11), .pdd (16000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 7), .pdd (255000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 8), .pdd (119000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 9), .pdd (69900) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 10), .pdd (46600) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 6), .pdd (1270000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 7), .pdd (398000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 8), .pdd (186000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 9), .pdd (109000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 6), .pdd (3610000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 7), .pdd (1130000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 8), .pdd (529000) { m := 1428, r := 0, t := 1 } 714 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m2_i0_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid2_eighteen_W_P (some B_mid1_eighteen_W_P) caps_18_w9_1 chain_18_P_m2_i0_r7 = true := by
  decide +kernel

def chain_18_P_m2_i0_r8 : WIntervalChainRat := {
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
        Rs := [1 / 250, 19 / 2000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000, 161 / 2000],
        ds := [639 / 10000000, 2969 / 10000000, 6561 / 5000000, 17497 / 10000000, 2333 / 1000000, 31107 / 10000000, 10369 / 2500000, 27651 / 5000000, 9217 / 1250000],
        B' := 62891 / 100,
        cert := { m := 1257, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 12), .pdd (710) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((3, 13), .pdd (553) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 10), .pdd (3060) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 11), .pdd (2090) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 12), .pdd (1540) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((4, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((5, 9), .pdd (12100) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 10), .pdd (7430) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 11), .pdd (5080) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 12), .pdd (3740) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((5, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((6, 8), .pdd (48900) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 9), .pdd (26000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 10), .pdd (16000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 11), .pdd (11000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((6, 12), .pdd (8070) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 7), .pdd (228000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 8), .pdd (96700) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 9), .pdd (51400) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 10), .pdd (31700) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((7, 11), .pdd (21700) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 6), .pdd (1540000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 7), .pdd (454000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 8), .pdd (193000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 9), .pdd (102000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 10), .pdd (63200) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 6), .pdd (3430000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 7), .pdd (1010000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 8), .pdd (430000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((9, 9), .pdd (229000) { m := 1428, r := 0, t := 1 } 714 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m2_i0_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid2_eighteen_W_P (some B_mid1_eighteen_W_P) caps_18_w9_1 chain_18_P_m2_i0_r8 = true := by
  decide +kernel

def chain_18_P_m2_i0_r9 : WIntervalChainRat := {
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
        Rs := [13 / 2000, 17 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000],
        ds := [1689 / 10000000, 9869 / 10000000, 3663 / 2500000, 19537 / 10000000, 521 / 200000, 17367 / 5000000, 5789 / 1250000, 247 / 40000],
        B' := 58691 / 100,
        cert := { m := 1173, r := 41 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 13), .pdd (823 / 10) { m := 1392, r := 0, t := 1 } 697 1 9 10),
        ((2, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 11), .pdd (322) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((3, 12), .pdd (258) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((3, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 9), .pdd (1500) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((4, 10), .pdd (1050) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((4, 11), .pdd (800) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((4, 12), .pdd (641) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((4, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((5, 8), .pdd (5560) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((5, 9), .pdd (3500) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((5, 10), .pdd (2460) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((5, 11), .pdd (1860) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((5, 12), .pdd (1490) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((5, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((6, 7), .pdd (23300) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((6, 8), .pdd (12400) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((6, 9), .pdd (7800) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((6, 10), .pdd (5480) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((6, 11), .pdd (4160) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((6, 12), .pdd (3330) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((7, 7), .pdd (48900) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((7, 8), .pdd (26000) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((7, 9), .pdd (16400) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((7, 10), .pdd (11500) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((7, 11), .pdd (8730) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((8, 6), .pdd (240000) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((8, 7), .pdd (97400) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((8, 8), .pdd (51900) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((8, 9), .pdd (32700) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((8, 10), .pdd (23000) { m := 1392, r := 0, t := 1 } 697 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m2_i0_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid2_eighteen_W_P (some B_mid1_eighteen_W_P) caps_18_w9_1 chain_18_P_m2_i0_r9 = true := by
  decide +kernel

def chain_18_P_m2_i0_r10 : WIntervalChainRat := {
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
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16],
        ds := [1531 / 5000000, 8839 / 10000000, 7309 / 5000000, 5003 / 2500000, 26683 / 10000000, 17789 / 5000000, 23719 / 5000000],
        B' := 58823 / 100,
        cert := { m := 1176, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 12), .pdd (139) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((2, 13), .pdd (113) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((2, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 11), .pdd (477) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((3, 12), .pdd (368) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((3, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 9), .pdd (2450) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((4, 10), .pdd (1640) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((4, 11), .pdd (1190) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((4, 12), .pdd (915) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((4, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((5, 8), .pdd (9680) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((5, 9), .pdd (5720) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((5, 10), .pdd (3820) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((5, 11), .pdd (2770) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((5, 12), .pdd (2130) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((5, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((6, 7), .pdd (43700) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((6, 8), .pdd (21600) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((6, 9), .pdd (12800) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((6, 10), .pdd (8500) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((6, 11), .pdd (6170) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((6, 12), .pdd (4760) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((7, 7), .pdd (91900) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((7, 8), .pdd (45300) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((7, 9), .pdd (26800) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((7, 10), .pdd (17900) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((7, 11), .pdd (13000) { m := 1385, r := 0, t := 1 } 693 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m2_i0_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid2_eighteen_W_P (some B_mid1_eighteen_W_P) caps_18_w9_1 chain_18_P_m2_i0_r10 = true := by
  decide +kernel

def chain_18_P_m2_i0_r11 : WIntervalChainRat := {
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
        Rs := [17 / 2000, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400],
        ds := [2889 / 10000000, 9011 / 10000000, 7309 / 5000000, 20363 / 10000000, 27151 / 10000000, 18101 / 5000000],
        B' := 61251 / 100,
        cert := { m := 1225, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 12), .pdd (335) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((2, 13), .pdd (251) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((2, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 11), .pdd (1250) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((3, 12), .pdd (884) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((3, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 9), .pdd (8240) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 10), .pdd (4800) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 11), .pdd (3120) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 12), .pdd (2200) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((5, 8), .pdd (38700) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((5, 9), .pdd (19200) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((5, 10), .pdd (11200) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((5, 11), .pdd (7270) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((5, 12), .pdd (5120) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((5, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((6, 7), .pdd (220000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((6, 8), .pdd (86200) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((6, 9), .pdd (42800) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((6, 10), .pdd (24900) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((6, 11), .pdd (16200) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((6, 12), .pdd (11400) { m := 1412, r := 0, t := 1 } 707 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m2_i0_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid2_eighteen_W_P (some B_mid1_eighteen_W_P) caps_18_w9_1 chain_18_P_m2_i0_r11 = true := by
  decide +kernel

private def Wlo_18_P_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_18_P_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 9

private def capsOf_18_P_m2 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_18_w9_1

private def chainOf_18_P_m2 (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_18_P_m2_i0_r4
  | _, 1 => chain_18_P_m2_i0_r5
  | _, 2 => chain_18_P_m2_i0_r6
  | _, 3 => chain_18_P_m2_i0_r7
  | _, 4 => chain_18_P_m2_i0_r8
  | _, 5 => chain_18_P_m2_i0_r9
  | _, 6 => chain_18_P_m2_i0_r10
  | _, _ => chain_18_P_m2_i0_r11

private def ivList_18_P_m2 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_eighteen_W_P_m2
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_eighteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 18 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_eighteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_eighteen_W_P primes_eighteen_W_P
    647 1 3 100 modulus_eighteen_W_P primes_eighteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_eighteen_W_P.toFinset, q) = NQ_eighteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_eighteen_W_P_eq.symm)
  have hdvd : 232792560 * NQ_eighteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_18_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 18) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_eighteen_W_P) (Q := primes_eighteen_W_P.toFinset) (facs := facsBase18)
    (tab := GcdShiftGen.dmaxTable 18) (Mn := StagedCells.sharpM_18)
    (B_mid := B_mid2_eighteen_W_P) (B_prior := (some B_mid1_eighteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_18_ok hdvd GcdShiftGen.checkDmaxTable_18_ok sharpM_18_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_eighteen_W_P_m1 hprev hprime_divs v hv hprim)
    ivList_18_P_m2 Wlo_18_P_m2 Whi_18_P_m2 capsOf_18_P_m2 (fun _ => Fin 8) chainOf_18_P_m2
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_18_P_m2], by norm_num [Wlo_18_P_m2]; linarith, by norm_num [Whi_18_P_m2]; linarith⟩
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
    · have hrcap : scCap18 r a ≤ (chainOf_18_P_m2 iv ⟨r - 4, by omega⟩).Dcell := by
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
      have hr_eq : (chainOf_18_P_m2 iv ⟨r - 4, by omega⟩).r = r := by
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
    · have hr_eq : (chainOf_18_P_m2 iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_18_P_m2 iv ⟨7, by omega⟩).Dcell = 34271896307633 := by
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
      · rw [show chainOf_18_P_m2 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_18_P_m2_i0_r4 from rfl]; dsimp only [chain_18_P_m2_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2904 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P_m2 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_18_P_m2_i0_r5 from rfl]; dsimp only [chain_18_P_m2_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (4627 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P_m2 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_18_P_m2_i0_r6 from rfl]; dsimp only [chain_18_P_m2_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (3671 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P_m2 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_18_P_m2_i0_r7 from rfl]; dsimp only [chain_18_P_m2_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (290) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P_m2 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_18_P_m2_i0_r8 from rfl]; dsimp only [chain_18_P_m2_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P_m2 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_18_P_m2_i0_r9 from rfl]; dsimp only [chain_18_P_m2_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P_m2 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_18_P_m2_i0_r10 from rfl]; dsimp only [chain_18_P_m2_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (381 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_18_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P_m2 ⟨0, hiv⟩ ⟨7, hck⟩ = chain_18_P_m2_i0_r11 from rfl]; dsimp only [chain_18_P_m2_i0_r11]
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
        (by simpa [capsOf_18_P_m2, caps_18_w9_1] using hRle) (by simpa [capsOf_18_P_m2, caps_18_w9_1] using hcap_ne) s hs
      simpa [Whi_18_P_m2] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_18_P_m2_i0_r4_ok
      · exact chain_18_P_m2_i0_r5_ok
      · exact chain_18_P_m2_i0_r6_ok
      · exact chain_18_P_m2_i0_r7_ok
      · exact chain_18_P_m2_i0_r8_ok
      · exact chain_18_P_m2_i0_r9_ok
      · exact chain_18_P_m2_i0_r10_ok
      · exact chain_18_P_m2_i0_r11_ok

def B_mid3_eighteen_W_P : ℚ := 647

def chain_18_P_m3_i0_r4 : WIntervalChainRat := {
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
        Rs := [1 / 342, 2 / 323, 1 / 100, 39 / 2000, 27 / 1000, 19 / 500, 47 / 1000, 103 / 2000, 127 / 2000, 71 / 1000, 161 / 2000, 12 / 133, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 24661 / 100000000, 43511 / 50000000, 11603 / 10000000, 154707 / 100000000, 206277 / 100000000, 68759 / 25000000, 73343 / 20000000, 244477 / 50000000, 651939 / 100000000, 217313 / 25000000, 389029 / 20000000],
        B' := 3771 / 5,
        cert := { m := 1508, r := 2 / 5, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (191 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .pdd (211 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (323 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (174 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .pdd (194 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (731 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (78) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .pdd (841 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (121) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (131) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (141) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (150) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 8), .pdd (239) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 9), .pdd (260) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 10), .pdd (281) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 11), .pdd (302) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (584) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (635) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (690) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (746) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 7), .pdd (1030) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 8), .pdd (1120) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 9), .pdd (1210) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 6), .pdd (2090) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 7), .pdd (2240) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 8), .pdd (2430) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 6), .pdd (4070) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 7), .pdd (4350) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 1437700000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 47 / 2000, 33 / 1000, 83 / 2000, 51 / 1000, 127 / 2000, 37 / 500, 161 / 2000, 43 / 500, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 10211 / 10000000, 136147 / 100000000, 18153 / 10000000, 242041 / 100000000, 161361 / 50000000, 430297 / 100000000, 57373 / 10000000, 382487 / 50000000, 509983 / 50000000, 271991 / 20000000],
        B' := 73771 / 100,
        cert := { m := 1475, r := 21 / 50, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (249 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 11), .pdd (231 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (233 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (239 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 10), .pdd (102) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (102) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (103) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .pdd (106) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 8), .pdd (238) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (233) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (231) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (232) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (234) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 8), .pdd (502) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 9), .pdd (491) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 10), .pdd (488) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 11), .pdd (490) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (954) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (906) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (887) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (882) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 6), .pdd (2080) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 7), .pdd (1860) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 8), .pdd (1770) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 9), .pdd (1730) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 6), .pdd (4740) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 7), .pdd (4230) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 8), .pdd (4020) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 5), .pdd (14200) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 6), .pdd (11100) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 7), .pdd (9900) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 5), .pdd (19100) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 6), .pdd (14900) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 230150000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 27 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 141 / 2000, 161 / 2000, 11 / 125, 13 / 125, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 6739 / 50000000, 38101 / 50000000, 101603 / 100000000, 135471 / 100000000, 180629 / 100000000, 240839 / 100000000, 321119 / 100000000, 428159 / 100000000, 570879 / 100000000, 761173 / 100000000, 507449 / 50000000, 676599 / 50000000],
        B' := 36683 / 50,
        cert := { m := 1467, r := 8 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 13), .pdd (137 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .pdd (283 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 11), .pdd (643 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (62) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (307 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 9), .pdd (133) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (124) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (118) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (114) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .pdd (113) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 8), .pdd (317) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (286) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (267) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (254) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (246) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 7), .pdd (732) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 8), .pdd (627) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 9), .pdd (566) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 10), .pdd (528) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 11), .pdd (503) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 6), .pdd (2080) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (1620) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (1390) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (1260) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (1170) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 6), .pdd (4180) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 7), .pdd (3260) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 8), .pdd (2790) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 9), .pdd (2520) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 5), .pdd (14100) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 6), .pdd (9070) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 7), .pdd (7070) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 8), .pdd (6050) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 5), .pdd (21600) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 6), .pdd (14000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 7), .pdd (10900) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 146650000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 29 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000, 161 / 2000, 191 / 2000, 13 / 125, 13 / 125, 47 / 400],
        ds := [3419 / 100000000, 6739 / 50000000, 80919 / 100000000, 26973 / 25000000, 8991 / 6250000, 2997 / 1562500, 51149 / 20000000, 170497 / 50000000, 454659 / 100000000, 606213 / 100000000, 161657 / 20000000, 538857 / 50000000, 179619 / 12500000],
        B' := 72771 / 100,
        cert := { m := 1455, r := 21 / 50, t := 4 }
      },
      closures := [
        ((4, 10), .pdd (352 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (331 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (316 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (62) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((8, 6), .pdd (2370) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (1790) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (1490) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (1320) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (1210) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 5), .pdd (14000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 6), .pdd (8640) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 7), .pdd (6500) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 8), .pdd (5430) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((13, 4), .pdd (338000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((13, 5), .pdd (131000) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 75751000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 1 / 125, 19 / 1000, 33 / 1000, 41 / 1000, 13 / 250, 1 / 16, 293 / 4000, 161 / 2000, 393 / 4000, 13 / 125, 209 / 2000, 263 / 2000],
        ds := [3419 / 100000000, 22177 / 100000000, 2699 / 3125000, 57579 / 50000000, 19193 / 12500000, 102363 / 50000000, 272969 / 100000000, 363959 / 100000000, 485279 / 100000000, 647039 / 100000000, 862719 / 100000000, 1150293 / 100000000, 509709 / 20000000],
        B' := 71221 / 100,
        cert := { m := 1424, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (78 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 12), .pdd (329 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (319 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .pdd (162 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 10), .pdd (723 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (667 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (627 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (607 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 7), .pdd (586) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 8), .pdd (471) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (406) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (364) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (336) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (316) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 5), .pdd (19300) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 6), .pdd (11100) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 7), .pdd (7920) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 8), .pdd (6380) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 4), .pdd (341000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 5), .pdd (120000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 6), .pdd (68700) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((13, 4), .pdd (341000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((13, 5), .pdd (119000) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 13528000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 1 / 100, 47 / 2000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000, 13 / 100, 279 / 2000],
        ds := [3419 / 100000000, 1143 / 3125000, 5691 / 5000000, 1897 / 1250000, 202347 / 100000000, 67449 / 25000000, 22483 / 6250000, 239819 / 50000000, 319759 / 50000000, 852691 / 100000000, 568461 / 50000000, 1515897 / 100000000, 505299 / 25000000],
        B' := 13699 / 20,
        cert := { m := 1369, r := 9 / 10, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (96 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 15), .pdd (191 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (459 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 12), .pdd (207 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (387 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .pdd (191 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 9), .pdd (140) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 10), .pdd (118) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (104) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (468 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (175 / 2) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (409) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 9), .pdd (326) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (275) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (242) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (218) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 7), .pdd (1250) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 8), .pdd (910) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (727) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (614) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (539) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (486) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 5), .pdd (32600) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 6), .pdd (15600) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 7), .pdd (9820) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 8), .pdd (7170) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 9), .pdd (5720) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 4), .pdd (351000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 5), .pdd (93700) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 6), .pdd (44900) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 7), .pdd (28300) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 4), .pdd (530000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 5), .pdd (142000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 6), .pdd (67800) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((13, 4), .pdd (1010000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((13, 5), .pdd (270000) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 654600000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 17 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000, 13 / 100, 601 / 4000],
        ds := [639 / 10000000, 9837 / 10000000, 3279 / 2500000, 17489 / 10000000, 23319 / 10000000, 31093 / 10000000, 20729 / 5000000, 27639 / 5000000, 9213 / 1250000, 98273 / 10000000, 131031 / 10000000, 174709 / 10000000, 116473 / 5000000],
        B' := 65637 / 100,
        cert := { m := 1312, r := 37 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 13), .pdd (28) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 14), .pdd (131 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 15), .pdd (249 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (993 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 12), .pdd (833 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (366 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((13, 3), .pdd (252000000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((13, 4), .pdd (7830000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((13, 5), .pdd (1300000) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 27340000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000, 13 / 100, 601 / 4000],
        ds := [1531 / 5000000, 8839 / 10000000, 1637 / 1250000, 8731 / 5000000, 23283 / 10000000, 7761 / 2500000, 2587 / 625000, 5519 / 1000000, 73587 / 10000000, 98117 / 10000000, 130823 / 10000000, 174431 / 10000000, 9303 / 400000],
        B' := 32169 / 50,
        cert := { m := 1286, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (277 / 100) { m := 1312, r := 0, t := 1 } 657 0 0 1),
        ((1, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 12), .pdd (189 / 25) { m := 1312, r := 0, t := 1 } 657 0 0 1),
        ((2, 13), .pdd (749 / 100) { m := 1312, r := 0, t := 1 } 657 0 0 1),
        ((2, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_m3_i0_r4_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid3_eighteen_W_P (some B_mid2_eighteen_W_P) caps_18_w9_1 chain_18_P_m3_i0_r4 = true := by
  decide +kernel

def chain_18_P_m3_i0_r5 : WIntervalChainRat := {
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
        Rs := [1 / 342, 2 / 323, 1 / 80, 43 / 2000, 3 / 100, 41 / 1000, 51 / 1000, 23 / 400, 127 / 2000, 157 / 2000, 161 / 2000, 12 / 133],
        ds := [3419 / 100000000, 2383 / 20000000, 47159 / 100000000, 86413 / 100000000, 57609 / 50000000, 19203 / 12500000, 204833 / 100000000, 273111 / 100000000, 364149 / 100000000, 485533 / 100000000, 323689 / 50000000, 863171 / 100000000],
        B' := 74101 / 100,
        cert := { m := 1482, r := 1 / 50, t := 2 }
      },
      closures := [
        ((3, 14), .pdd (96 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .pdd (209 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (357 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (393 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .pdd (43) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (351 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (74) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (411 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .pdd (453 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (131) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (139) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (146) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (162) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 8), .pdd (256) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 9), .pdd (270) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 10), .pdd (285) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 11), .pdd (301) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (584) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (611) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (644) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (680) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 7), .pdd (1400) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 8), .pdd (1460) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 9), .pdd (1540) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 6), .pdd (2110) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 7), .pdd (2140) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 8), .pdd (2240) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 6), .pdd (5830) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 7), .pdd (5930) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 264460000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 27 / 1000, 39 / 1000, 51 / 1000, 123 / 2000, 127 / 2000, 161 / 2000, 161 / 2000, 13 / 125, 13 / 125],
        ds := [3419 / 100000000, 6739 / 50000000, 5357 / 6250000, 114283 / 100000000, 76189 / 50000000, 203171 / 100000000, 54179 / 20000000, 180597 / 50000000, 60199 / 12500000, 642123 / 100000000, 214041 / 25000000, 71347 / 6250000],
        B' := 17797 / 25,
        cert := { m := 1423, r := 19 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (143 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (131 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .pdd (136 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 11), .pdd (547 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (283 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (294 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 9), .pdd (119) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (113) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (110) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (113) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .pdd (118) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 8), .pdd (254) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (235) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (224) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (217) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (224) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 7), .pdd (591) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 8), .pdd (523) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 9), .pdd (484) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 10), .pdd (461) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 11), .pdd (446) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (1690) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (1490) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (1380) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (1320) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 6), .pdd (3110) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 7), .pdd (2530) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 8), .pdd (2240) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 9), .pdd (2070) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 6), .pdd (9230) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 7), .pdd (7500) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 8), .pdd (6630) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 5), .pdd (15200) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 6), .pdd (10400) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 7), .pdd (8440) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 5), .pdd (42600) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 6), .pdd (29100) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 10393000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 11 / 1000, 9 / 400, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 221 / 2000, 13 / 100],
        ds := [3419 / 100000000, 1799 / 4000000, 130839 / 100000000, 174453 / 100000000, 46521 / 20000000, 15507 / 5000000, 413521 / 100000000, 275681 / 50000000, 14703 / 2000000, 4901 / 500000, 653467 / 50000000, 7327 / 390625],
        B' := 6623 / 10,
        cert := { m := 1324, r := 3 / 5, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (189 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 15), .pdd (187 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (459 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 12), .pdd (44) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (214 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .pdd (42) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 9), .pdd (132) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 10), .pdd (112) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (991 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (949 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (462 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (384) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 9), .pdd (308) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (262) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (231) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (221) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 7), .pdd (1160) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 8), .pdd (855) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (687) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (584) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (515) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (493) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 7), .pdd (2440) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 8), .pdd (1800) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 9), .pdd (1440) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 10), .pdd (1230) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 11), .pdd (1080) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 6), .pdd (7630) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (4860) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (3580) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (2880) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (2450) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 5), .pdd (29500) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 6), .pdd (14300) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 7), .pdd (9140) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 8), .pdd (6740) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 9), .pdd (5420) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 5), .pdd (51600) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 6), .pdd (25100) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 7), .pdd (16000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 8), .pdd (11800) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 4), .pdd (337000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 5), .pdd (92400) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 6), .pdd (45000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 7), .pdd (28700) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 4), .pdd (468000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 5), .pdd (128000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 6), .pdd (62400) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 42117000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000, 13 / 100],
        ds := [1531 / 5000000, 8839 / 10000000, 13207 / 10000000, 1761 / 1000000, 23481 / 10000000, 7827 / 2500000, 2609 / 625000, 55659 / 10000000, 74213 / 10000000, 98951 / 10000000, 26387 / 2000000, 87957 / 5000000],
        B' := 63631 / 100,
        cert := { m := 1272, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (19 / 5) { m := 1324, r := 0, t := 1 } 663 1 7 10),
        ((1, 16), .pdd (77 / 20) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 12), .pdd (54 / 5) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((2, 13), .pdd (54 / 5) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((2, 14), .pdd (109 / 10) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (143 / 5) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((3, 12), .pdd (57 / 2) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((3, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((11, 4), .pdd (59200) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((11, 5), .pdd (27900) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((11, 6), .pdd (18200) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((11, 7), .pdd (13900) { m := 1324, r := 0, t := 1 } 663 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m3_i0_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid3_eighteen_W_P (some B_mid2_eighteen_W_P) caps_18_w9_1 chain_18_P_m3_i0_r5 = true := by
  decide +kernel

def chain_18_P_m3_i0_r6 : WIntervalChainRat := {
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
        Rs := [1 / 342, 2 / 323, 13 / 1000, 23 / 1000, 33 / 1000, 41 / 1000, 51 / 1000, 127 / 2000, 17 / 250, 161 / 2000, 161 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000],
        B' := 35957 / 50,
        cert := { m := 1438, r := 7 / 25, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (132 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 11), .pdd (229 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (246 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (105 / 2) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 10), .pdd (911 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (491 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (105) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .pdd (113) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (200) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (213) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (229) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (246) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 8), .pdd (411) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 9), .pdd (411) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 10), .pdd (437) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 11), .pdd (472) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (760) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (742) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (743) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (790) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 6), .pdd (2080) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 7), .pdd (1930) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 8), .pdd (1890) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 9), .pdd (1890) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 6), .pdd (3630) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 7), .pdd (3370) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 8), .pdd (3290) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 6), .pdd (11000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 7), .pdd (10200) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 18470000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 19 / 2000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 13 / 125],
        ds := [3419 / 100000000, 8169 / 25000000, 58041 / 50000000, 154777 / 100000000, 20637 / 10000000, 275161 / 100000000, 183441 / 50000000, 61147 / 12500000, 130447 / 20000000, 869647 / 100000000, 115953 / 10000000],
        B' := 66667 / 100,
        cert := { m := 1333, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (91 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 12), .pdd (393 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (387 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .pdd (192 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 10), .pdd (909 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (873 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (851 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (839 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (259) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 9), .pdd (218) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (201) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (193) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (188) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 7), .pdd (741) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 8), .pdd (578) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (485) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (448) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (431) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (420) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 7), .pdd (1560) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 8), .pdd (1210) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 9), .pdd (1020) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 10), .pdd (942) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 11), .pdd (905) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 6), .pdd (4520) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (3100) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (2420) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (2030) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (1880) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 5), .pdd (15700) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 6), .pdd (8500) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 7), .pdd (5840) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 8), .pdd (4550) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 9), .pdd (3820) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 5), .pdd (27500) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 6), .pdd (14900) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 7), .pdd (10200) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 8), .pdd (7970) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 5), .pdd (62300) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 6), .pdd (33700) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 7), .pdd (23100) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 54263000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000],
        ds := [1959 / 10000000, 9941 / 10000000, 1687 / 1250000, 3599 / 2000000, 11997 / 5000000, 31993 / 10000000, 21329 / 5000000, 28439 / 5000000, 37919 / 5000000, 50559 / 5000000, 5393 / 400000],
        B' := 62873 / 100,
        cert := { m := 1257, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (131 / 25) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((1, 16), .pdd (261 / 50) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 12), .pdd (147 / 10) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((2, 13), .pdd (72 / 5) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((2, 14), .pdd (141 / 10) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (401 / 10) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((3, 12), .pdd (194 / 5) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((3, 13), .pdd (379 / 10) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 9), .pdd (114) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((4, 10), .pdd (105) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((4, 11), .pdd (997 / 10) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((4, 12), .pdd (193 / 2) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((11, 4), .pdd (131000) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((11, 5), .pdd (50400) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((11, 6), .pdd (29100) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((11, 7), .pdd (20400) { m := 1333, r := 0, t := 1 } 667 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m3_i0_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid3_eighteen_W_P (some B_mid2_eighteen_W_P) caps_18_w9_1 chain_18_P_m3_i0_r6 = true := by
  decide +kernel

def chain_18_P_m3_i0_r7 : WIntervalChainRat := {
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
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 27 / 1000, 81 / 2000, 51 / 1000, 121 / 2000, 127 / 2000, 161 / 2000, 161 / 2000],
        ds := [3419 / 100000000, 6739 / 50000000, 95487 / 100000000, 31829 / 25000000, 33951 / 20000000, 226341 / 100000000, 75447 / 25000000, 25149 / 6250000, 536513 / 100000000, 715351 / 100000000],
        B' := 67621 / 100,
        cert := { m := 1352, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 13), .pdd (154 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .pdd (158 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 11), .pdd (659 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (673 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (69) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 9), .pdd (121) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (122) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (124) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (126) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .pdd (129) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 8), .pdd (256) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (254) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (257) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (261) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (267) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 7), .pdd (586) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 8), .pdd (549) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 9), .pdd (545) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 10), .pdd (549) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 11), .pdd (559) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (1610) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (1510) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (1500) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (1510) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 6), .pdd (2940) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 7), .pdd (2410) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 8), .pdd (2250) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 9), .pdd (2240) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 6), .pdd (8720) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 7), .pdd (7140) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 8), .pdd (6680) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 123720000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000],
        ds := [1209 / 10000000, 10413 / 10000000, 3471 / 2500000, 18513 / 10000000, 4937 / 2000000, 16457 / 5000000, 21943 / 5000000, 11703 / 2000000, 78021 / 10000000, 104029 / 10000000],
        B' := 15487 / 25,
        cert := { m := 1238, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (223 / 25) { m := 1352, r := 0, t := 1 } 677 1 7 10),
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 12), .pdd (136 / 5) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((2, 13), .pdd (126 / 5) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((2, 14), .pdd (119 / 5) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (789 / 10) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((3, 12), .pdd (359 / 5) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((3, 13), .pdd (333 / 5) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 9), .pdd (260) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((4, 10), .pdd (222) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((4, 11), .pdd (196) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((4, 12), .pdd (178) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (751) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((5, 9), .pdd (606) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((5, 10), .pdd (517) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((5, 11), .pdd (457) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((5, 12), .pdd (416) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 7), .pdd (2330) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((6, 8), .pdd (1670) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((6, 9), .pdd (1350) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((6, 10), .pdd (1150) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((6, 11), .pdd (1020) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((6, 12), .pdd (928) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((7, 7), .pdd (4900) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((7, 8), .pdd (3520) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((7, 9), .pdd (2840) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((7, 10), .pdd (2420) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((7, 11), .pdd (2140) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((8, 6), .pdd (16900) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((8, 7), .pdd (9760) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((8, 8), .pdd (7010) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((8, 9), .pdd (5660) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((8, 10), .pdd (4820) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((9, 5), .pdd (73400) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((9, 6), .pdd (31700) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((9, 7), .pdd (18400) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((9, 8), .pdd (13200) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((9, 9), .pdd (10600) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((10, 5), .pdd (129000) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((10, 6), .pdd (55500) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((10, 7), .pdd (32200) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((10, 8), .pdd (23100) { m := 1352, r := 0, t := 1 } 677 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m3_i0_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid3_eighteen_W_P (some B_mid2_eighteen_W_P) caps_18_w9_1 chain_18_P_m3_i0_r7 = true := by
  decide +kernel

def chain_18_P_m3_i0_r8 : WIntervalChainRat := {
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
        Rs := [1 / 342, 19 / 2000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 161 / 2000],
        ds := [3419 / 100000000, 8169 / 25000000, 131233 / 100000000, 87489 / 50000000, 29163 / 12500000, 311073 / 100000000, 82953 / 20000000, 553021 / 100000000, 368681 / 50000000],
        B' := 63367 / 100,
        cert := { m := 1267, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (193 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 12), .pdd (211 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (413 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .pdd (204 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 10), .pdd (989 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (472 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (457 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (179 / 2) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (261) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 9), .pdd (235) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (219) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (209) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (202) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 7), .pdd (683) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 8), .pdd (581) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (523) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (488) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (466) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (451) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 7), .pdd (1440) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 8), .pdd (1220) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 9), .pdd (1100) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 10), .pdd (1030) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 11), .pdd (978) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 6), .pdd (3710) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (2860) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (2430) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (2190) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (2040) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 6), .pdd (8290) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 7), .pdd (6380) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 8), .pdd (5430) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 9), .pdd (4890) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m3_i0_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid3_eighteen_W_P (some B_mid2_eighteen_W_P) caps_18_w9_1 chain_18_P_m3_i0_r8 = true := by
  decide +kernel

def chain_18_P_m3_i0_r9 : WIntervalChainRat := {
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
        Rs := [1 / 250, 17 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000],
        ds := [639 / 10000000, 5459 / 5000000, 3663 / 2500000, 19537 / 10000000, 521 / 200000, 17367 / 5000000, 5789 / 1250000, 247 / 40000],
        B' := 2379 / 4,
        cert := { m := 1189, r := 1 / 2, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 13), .pdd (132 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 14), .pdd (124 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 15), .pdd (118 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (413 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 12), .pdd (747 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (69) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 9), .pdd (278) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 10), .pdd (234) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (206) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (186) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (817) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 9), .pdd (648) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (546) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (479) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (433) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 7), .pdd (2520) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 8), .pdd (1820) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (1440) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (1220) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (1070) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (965) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 7), .pdd (5290) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 8), .pdd (3830) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 9), .pdd (3040) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 10), .pdd (2560) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 11), .pdd (2240) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 6), .pdd (17000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (10500) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (7630) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (6050) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (5100) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m3_i0_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid3_eighteen_W_P (some B_mid2_eighteen_W_P) caps_18_w9_1 chain_18_P_m3_i0_r9 = true := by
  decide +kernel

def chain_18_P_m3_i0_r10 : WIntervalChainRat := {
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
        Rs := [13 / 2000, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16],
        ds := [1689 / 10000000, 10211 / 10000000, 7309 / 5000000, 5003 / 2500000, 26683 / 10000000, 17789 / 5000000, 23719 / 5000000],
        B' := 14807 / 25,
        cert := { m := 1184, r := 14 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (141 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 12), .pdd (551 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 13), .pdd (241 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 14), .pdd (216 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (171) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 12), .pdd (145) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (127) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 9), .pdd (679) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 10), .pdd (523) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (426) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (362) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (2230) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 9), .pdd (1580) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (1220) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (993) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (843) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 7), .pdd (7960) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 8), .pdd (4980) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (3530) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (2720) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (2210) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (1880) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 7), .pdd (16700) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 8), .pdd (10500) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 9), .pdd (7420) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 10), .pdd (5710) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((7, 11), .pdd (4650) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m3_i0_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid3_eighteen_W_P (some B_mid2_eighteen_W_P) caps_18_w9_1 chain_18_P_m3_i0_r10 = true := by
  decide +kernel

def chain_18_P_m3_i0_r11 : WIntervalChainRat := {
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
        Rs := [9 / 2000, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400],
        ds := [809 / 10000000, 5509 / 5000000, 14691 / 10000000, 20363 / 10000000, 27151 / 10000000, 18101 / 5000000],
        B' := 62211 / 100,
        cert := { m := 1244, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (13) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((1, 17), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 12), .pdd (413 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 13), .pdd (37) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 14), .pdd (339 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 11), .pdd (125) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 12), .pdd (109) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (977 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 9), .pdd (461) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 10), .pdd (369) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (311) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (271) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1294, r := 0, t := 1 }),
        ((5, 8), .pdd (1440) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 9), .pdd (1070) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (860) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (724) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (632) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .dmax { m := 1294, r := 0, t := 1 }),
        ((6, 7), .pdd (4820) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 8), .pdd (3210) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (2390) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (1920) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (1610) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (1410) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_m3_i0_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_mid3_eighteen_W_P (some B_mid2_eighteen_W_P) caps_18_w9_1 chain_18_P_m3_i0_r11 = true := by
  decide +kernel

private def Wlo_18_P_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_18_P_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 9

private def capsOf_18_P_m3 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_18_w9_1

private def chainOf_18_P_m3 (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_18_P_m3_i0_r4
  | _, 1 => chain_18_P_m3_i0_r5
  | _, 2 => chain_18_P_m3_i0_r6
  | _, 3 => chain_18_P_m3_i0_r7
  | _, 4 => chain_18_P_m3_i0_r8
  | _, 5 => chain_18_P_m3_i0_r9
  | _, 6 => chain_18_P_m3_i0_r10
  | _, _ => chain_18_P_m3_i0_r11

private def ivList_18_P_m3 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_eighteen_W_P_m3
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_eighteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 18 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid3_eighteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_eighteen_W_P primes_eighteen_W_P
    647 1 3 100 modulus_eighteen_W_P primes_eighteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_eighteen_W_P.toFinset, q) = NQ_eighteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_eighteen_W_P_eq.symm)
  have hdvd : 232792560 * NQ_eighteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_18_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 18) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_eighteen_W_P) (Q := primes_eighteen_W_P.toFinset) (facs := facsBase18)
    (tab := GcdShiftGen.dmaxTable 18) (Mn := StagedCells.sharpM_18)
    (B_mid := B_mid3_eighteen_W_P) (B_prior := (some B_mid2_eighteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_18_ok hdvd GcdShiftGen.checkDmaxTable_18_ok sharpM_18_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_eighteen_W_P_m2 hprev hprime_divs v hv hprim)
    ivList_18_P_m3 Wlo_18_P_m3 Whi_18_P_m3 capsOf_18_P_m3 (fun _ => Fin 8) chainOf_18_P_m3
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_18_P_m3], by norm_num [Wlo_18_P_m3]; linarith, by norm_num [Whi_18_P_m3]; linarith⟩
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
    · have hrcap : scCap18 r a ≤ (chainOf_18_P_m3 iv ⟨r - 4, by omega⟩).Dcell := by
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
      have hr_eq : (chainOf_18_P_m3 iv ⟨r - 4, by omega⟩).r = r := by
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
    · have hr_eq : (chainOf_18_P_m3 iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_18_P_m3 iv ⟨7, by omega⟩).Dcell = 34271896307633 := by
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
      · rw [show chainOf_18_P_m3 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_18_P_m3_i0_r4 from rfl]; dsimp only [chain_18_P_m3_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2904 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P_m3 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_18_P_m3_i0_r5 from rfl]; dsimp only [chain_18_P_m3_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (4627 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P_m3 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_18_P_m3_i0_r6 from rfl]; dsimp only [chain_18_P_m3_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (3671 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P_m3 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_18_P_m3_i0_r7 from rfl]; dsimp only [chain_18_P_m3_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (290) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P_m3 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_18_P_m3_i0_r8 from rfl]; dsimp only [chain_18_P_m3_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P_m3 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_18_P_m3_i0_r9 from rfl]; dsimp only [chain_18_P_m3_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P_m3 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_18_P_m3_i0_r10 from rfl]; dsimp only [chain_18_P_m3_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (381 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_18_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P_m3 ⟨0, hiv⟩ ⟨7, hck⟩ = chain_18_P_m3_i0_r11 from rfl]; dsimp only [chain_18_P_m3_i0_r11]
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
        (by simpa [capsOf_18_P_m3, caps_18_w9_1] using hRle) (by simpa [capsOf_18_P_m3, caps_18_w9_1] using hcap_ne) s hs
      simpa [Whi_18_P_m3] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_18_P_m3_i0_r4_ok
      · exact chain_18_P_m3_i0_r5_ok
      · exact chain_18_P_m3_i0_r6_ok
      · exact chain_18_P_m3_i0_r7_ok
      · exact chain_18_P_m3_i0_r8_ok
      · exact chain_18_P_m3_i0_r9_ok
      · exact chain_18_P_m3_i0_r10_ok
      · exact chain_18_P_m3_i0_r11_ok

def chain_18_P_i0_r4 : WIntervalChainRat := {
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
        Rs := [1 / 342, 2 / 323, 21 / 2000, 41 / 2000, 57 / 2000, 41 / 1000, 51 / 1000, 57 / 1000, 127 / 2000, 2 / 25, 161 / 2000, 181 / 2000, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 28761 / 100000000, 87447 / 100000000, 116597 / 100000000, 155463 / 100000000, 41457 / 20000000, 276381 / 100000000, 368509 / 100000000, 245673 / 50000000, 655129 / 100000000, 436753 / 50000000, 1925307 / 100000000],
        B' := 75251 / 100,
        cert := { m := 1505, r := 1 / 50, t := 2 }
      },
      closures := [
        ((3, 14), .pdd (33 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .pdd (87 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (137 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (19 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .pdd (131 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (29 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (56 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (323 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .pdd (112 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (77 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (131 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (81 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (146 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (41 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (317 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (539 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (417 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (43 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (401 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (31 / 4) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (66 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (403 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (234 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (181 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (189 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (289 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (67 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (279 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (171 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 5), .pdd (111 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 6), .pdd (21 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 1192000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 7 / 500, 53 / 2000, 69 / 2000, 6 / 125, 57 / 1000, 127 / 2000, 161 / 2000, 161 / 2000, 13 / 125, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 63057 / 100000000, 20379 / 20000000, 135861 / 100000000, 181149 / 100000000, 241533 / 100000000, 80511 / 25000000, 26837 / 6250000, 572523 / 100000000, 152673 / 20000000, 50891 / 5000000, 678547 / 50000000],
        B' := 73621 / 100,
        cert := { m := 1472, r := 21 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (33 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .pdd (87 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 11), .pdd (139 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (47 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (62 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .pdd (327 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (151 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (117 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (84 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (114 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .pdd (599 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (79 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (273 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (106 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (609 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (33 / 4) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (43 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (69 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (149 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (37 / 4) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (133 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (407 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (409 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (141 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (219 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (121 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (609 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (61 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (211 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (717 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (181 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (363 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 5), .pdd (56 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (807 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (203 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 5), .pdd (629 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 6), .pdd (113 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 194790000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 3 / 100, 41 / 1000, 51 / 1000, 1 / 16, 293 / 4000, 161 / 2000, 393 / 4000, 13 / 125, 14 / 125, 279 / 2000],
        ds := [3419 / 100000000, 6739 / 50000000, 9869 / 10000000, 132633 / 100000000, 35369 / 20000000, 117897 / 50000000, 39299 / 12500000, 41919 / 10000000, 558921 / 100000000, 745229 / 100000000, 993639 / 100000000, 1324853 / 100000000, 2766223 / 100000000],
        B' := 140661 / 200,
        cert := { m := 1406, r := 61 / 100, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 13), .pdd (167 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .pdd (213 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 10), .pdd (36 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (49 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (51 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (323 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((5, 9), .pdd (21 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (153 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (209 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (271 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .pdd (687 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (71 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (453 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (33 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (901 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (117 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (309 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (561 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (224 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (131 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (89 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 6), .pdd (14 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (154 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (56 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (179 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (26) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 5), .pdd (311 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (231 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (203 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (369 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 4), .pdd (1443 / 500) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 5), .pdd (72 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 6), .pdd (429 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((13, 4), .pdd (59 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((13, 5), .pdd (147 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 5032000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 13 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000, 13 / 100, 601 / 4000],
        ds := [3419 / 100000000, 64173 / 100000000, 65863 / 50000000, 35127 / 20000000, 11709 / 5000000, 312241 / 100000000, 208161 / 50000000, 69387 / 12500000, 740129 / 100000000, 986839 / 100000000, 657893 / 50000000, 877191 / 50000000, 2339177 / 100000000],
        B' := 33271 / 50,
        cert := { m := 1330, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (29 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 15), .pdd (17 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 16), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 11), .pdd (187 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 12), .pdd (111 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (131 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .pdd (157 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 9), .pdd (59 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 10), .pdd (189 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (93 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (553 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (651 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((5, 8), .pdd (253 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (172 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (441 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (54 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (129 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((6, 7), .pdd (763 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (113 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (153 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (197 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (121 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (287 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 5), .pdd (177 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (36) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (601 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (444 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (121) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 4), .pdd (91 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 5), .pdd (511 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (103) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (173) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 4), .pdd (55 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 5), .pdd (386 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 6), .pdd (156) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((13, 3), .pdd (287 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((13, 4), .pdd (187 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((13, 5), .pdd (105) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 74787000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000, 13 / 100, 601 / 4000],
        ds := [1959 / 10000000, 4911 / 5000000, 13097 / 10000000, 17463 / 10000000, 4657 / 2000000, 31047 / 10000000, 41397 / 10000000, 55197 / 10000000, 73597 / 10000000, 9813 / 1000000, 3271 / 250000, 87227 / 5000000, 116303 / 5000000],
        B' := 16161 / 25,
        cert := { m := 1292, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (63 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((1, 16), .pdd (69 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((1, 17), .dmax { m := 1293, r := 0, t := 1 }),
        ((2, 12), .pdd (127 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 13), .pdd (11 / 4) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 14), .pdd (153 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1293, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i0_r4_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i0_r4 = true := by
  decide +kernel

def chain_18_P_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 55663200 / 4627,
  Dcell := 4295,
  W_lo := 1 / 2,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 153561 / 200,
    cert := { m := 1535, r := 61 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 5195100000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 13 / 400, 41 / 1000, 51 / 1000, 127 / 2000, 127 / 2000, 161 / 2000, 161 / 2000, 1 / 10],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 1407759 / 100000000],
        B' := 18248 / 25,
        cert := { m := 1459, r := 21 / 25, t := 6 }
      },
      closures := [
        ((3, 14), .pdd (67 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .pdd (7 / 4) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (81 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (23 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .pdd (78 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (143 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (217 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (13 / 4) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .pdd (461 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (49 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (13 / 4) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (493 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (739 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (43 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (403 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (669 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (101 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (173 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (97 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (182 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (121 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (137 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (123 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (23) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (53 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (77 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (86 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (8) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (116 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 5), .pdd (9 / 4) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 6), .pdd (987 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 77185000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 17 / 2000, 1 / 50, 33 / 1000, 41 / 1000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 13 / 125, 123 / 1000],
        ds := [3419 / 100000000, 25477 / 100000000, 116277 / 100000000, 155037 / 100000000, 51679 / 25000000, 137811 / 50000000, 367497 / 100000000, 489997 / 100000000, 65333 / 10000000, 871107 / 100000000, 290369 / 25000000, 1725027 / 100000000],
        B' := 27109 / 40,
        cert := { m := 1355, r := 9 / 20, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (32 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 16), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 12), .pdd (67 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (87 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .pdd (219 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 10), .pdd (37 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (99 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (269 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (7 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((5, 9), .pdd (251 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (359 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (241 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (327 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((6, 7), .pdd (37 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (163 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (509 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (182 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (979 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (133 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (97 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (137 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (107 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (153 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (103 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 6), .pdd (73 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (773 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (68 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (213 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (61 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 5), .pdd (61 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (687 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (29 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (257 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (401 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 5), .pdd (427 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (12) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (51 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (45) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 5), .pdd (193 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (136 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (288 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 4), .pdd (29 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 5), .pdd (67 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 6), .pdd (377 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 233800000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000, 13 / 100],
        ds := [809 / 10000000, 4961 / 5000000, 1323 / 1000000, 441 / 250000, 23521 / 10000000, 15681 / 5000000, 41817 / 10000000, 55757 / 10000000, 74343 / 10000000, 793 / 80000, 132167 / 10000000, 176223 / 10000000],
        B' := 129417 / 200,
        cert := { m := 1294, r := 17 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (32 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((1, 17), .dmax { m := 1293, r := 0, t := 1 }),
        ((2, 12), .pdd (89 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 13), .pdd (207 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 14), .pdd (47 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 11), .pdd (399 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 12), .pdd (471 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (109 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 9), .pdd (149 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 10), .pdd (871 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (248 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (117 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((5, 8), .pdd (143 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (87 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (203 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (231 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (273 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((11, 4), .pdd (146) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 5), .pdd (271) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (415) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (569) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 4), .pdd (221) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 5), .pdd (409) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((12, 6), .pdd (627) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 7766700000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000, 13 / 100],
        ds := [1531 / 5000000, 8839 / 10000000, 13207 / 10000000, 1761 / 1000000, 23481 / 10000000, 7827 / 2500000, 2609 / 625000, 55659 / 10000000, 74213 / 10000000, 98951 / 10000000, 26387 / 2000000, 87957 / 5000000],
        B' := 127261 / 200,
        cert := { m := 1272, r := 61 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (93 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((1, 16), .dmax { m := 1293, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1293, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i0_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i0_r5 = true := by
  decide +kernel

def chain_18_P_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 946144800 / 3671,
  Dcell := 73005,
  W_lo := 1 / 2,
  W_hi := 9,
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
        Rs := [1 / 342, 2 / 323, 7 / 500, 1 / 40, 33 / 1000, 21 / 500, 51 / 1000, 127 / 2000, 31 / 400, 161 / 2000, 93 / 1000],
        ds := [3419 / 100000000, 2383 / 20000000, 63057 / 100000000, 125373 / 100000000, 41791 / 25000000, 111443 / 50000000, 148591 / 50000000, 396243 / 100000000, 21133 / 4000000, 352217 / 50000000, 469623 / 50000000],
        B' := 139281 / 200,
        cert := { m := 1392, r := 81 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (67 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .pdd (177 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 11), .pdd (69 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (199 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (137 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1293, r := 9 / 10, t := 2 }),
        ((5, 10), .pdd (107 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (83 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (24 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .pdd (659 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (159 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (283 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (237 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (147 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (53 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (69 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (307 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (103 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (159 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (149 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (311 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (111 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (37 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (189 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (251 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (21 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (187 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (249 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (66 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (138 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 5), .pdd (223 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (431 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (229 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 1478100000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000, 113 / 1000],
        ds := [3599 / 100000000, 50757 / 50000000, 16919 / 12500000, 18047 / 10000000, 240627 / 100000000, 320837 / 100000000, 427783 / 100000000, 285189 / 50000000, 95063 / 12500000, 507003 / 50000000, 169001 / 12500000],
        B' := 16089 / 25,
        cert := { m := 1287, r := 3 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1293, r := 0, t := 1 }),
        ((2, 13), .pdd (33 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 14), .pdd (31 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 15), .pdd (9 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 16), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 11), .pdd (58 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 12), .pdd (287 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (69 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 9), .pdd (337 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 10), .pdd (112 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (577 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (357 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((5, 8), .pdd (587 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (393 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (52 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (67 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (167 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((6, 7), .pdd (181 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (131 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (35 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (233 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (30) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (371 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (19) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (55 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (184 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (489 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (63) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 6), .pdd (233 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (379 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (274 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (367 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (195 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 5), .pdd (113 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (439 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (713 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (103) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (138) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 5), .pdd (79 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (769 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (125) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (181) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 4), .pdd (49 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 5), .pdd (649 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 6), .pdd (126) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((11, 7), .pdd (205) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i0_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i0_r6 = true := by
  decide +kernel

def chain_18_P_i0_r7 : WIntervalChainRat := {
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
        Rs := [1 / 342, 7 / 1000, 17 / 1000, 7 / 250, 41 / 1000, 51 / 1000, 1 / 16, 9 / 125, 161 / 2000, 93 / 1000],
        ds := [3419 / 100000000, 8089 / 50000000, 9599 / 10000000, 171693 / 100000000, 57231 / 25000000, 19077 / 6250000, 6359 / 1562500, 108527 / 20000000, 361757 / 50000000, 482343 / 50000000],
        B' := 26227 / 40,
        cert := { m := 1311, r := 7 / 20, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (13 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 16), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 13), .pdd (9 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .pdd (229 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 10), .pdd (36 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (211 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (291 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (96 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((5, 9), .pdd (44 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (279 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (102 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (563 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .pdd (741 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (43 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (19 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (301 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (881 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (121 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (53 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (17 / 4) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (751 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (119 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (87 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 6), .pdd (19 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (111 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (222 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (157 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (249 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (101 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (236 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (189 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (167 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 5), .pdd (111 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (361 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (169 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (169 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    },
    {
      lamPrev := 12641000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200, 393 / 4000],
        ds := [1531 / 5000000, 8839 / 10000000, 111 / 80000, 37 / 20000, 24667 / 10000000, 3289 / 1000000, 21927 / 5000000, 58473 / 10000000, 19491 / 2500000, 6497 / 625000],
        B' := 15316 / 25,
        cert := { m := 1225, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (83 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((1, 16), .dmax { m := 1293, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1293, r := 0, t := 1 }),
        ((2, 12), .pdd (94 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 13), .pdd (411 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 11), .pdd (897 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 12), .pdd (248 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 9), .pdd (173 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 10), .pdd (99 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (223 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (247 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((5, 8), .pdd (341 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (403 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (463 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (52) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (115 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((6, 7), .pdd (319 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (76) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (449 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (103) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (116) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (128) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 6), .pdd (228) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (267) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (318) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (376) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (432) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 5), .pdd (347) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (429) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (503) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (599) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (708) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 5), .pdd (608) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 6), .pdd (751) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 7), .pdd (880) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((10, 8), .pdd (1050) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i0_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i0_r7 = true := by
  decide +kernel

def chain_18_P_i0_r8 : WIntervalChainRat := {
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
        Rs := [1 / 342, 21 / 2000, 9 / 400, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000, 17 / 200],
        ds := [3419 / 100000000, 10169 / 25000000, 73059 / 50000000, 7793 / 4000000, 259767 / 100000000, 86589 / 25000000, 28863 / 6250000, 9621 / 1562500, 820993 / 100000000],
        B' := 124987 / 200,
        cert := { m := 1249, r := 87 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (131 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 15), .pdd (157 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 16), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 11), .pdd (7 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 12), .pdd (183 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (23 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .pdd (141 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 9), .pdd (3 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 10), .pdd (11 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (151 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (79 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .pdd (249 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((5, 8), .pdd (219 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (7 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (257 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (141 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (461 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((6, 7), .pdd (67 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (487 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (781 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (57 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (157 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (41 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (563 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (51 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (82 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (241 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (33) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 6), .pdd (509 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (56 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (102 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (327 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (479 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 5), .pdd (84 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 6), .pdd (479 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 7), .pdd (211 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 8), .pdd (192 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((9, 9), .pdd (123 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i0_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i0_r8 = true := by
  decide +kernel

def chain_18_P_i0_r9 : WIntervalChainRat := {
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
        Rs := [1 / 250, 17 / 1000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16, 293 / 4000],
        ds := [639 / 10000000, 5459 / 5000000, 3663 / 2500000, 19537 / 10000000, 521 / 200000, 17367 / 5000000, 5789 / 1250000, 247 / 40000],
        B' := 118949 / 200,
        cert := { m := 1189, r := 49 / 100, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1293, r := 0, t := 1 }),
        ((2, 13), .pdd (31 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 14), .pdd (9 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 15), .pdd (103 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 16), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 11), .pdd (279 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 12), .pdd (17 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (101 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 9), .pdd (83 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 10), .pdd (549 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (347 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (423 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((5, 8), .pdd (137 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (967 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (64 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (81 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (197 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((6, 7), .pdd (987 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (153 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (108 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (57 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (361 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (44) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (207 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (321 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (453 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (60) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (379 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 6), .pdd (117 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 7), .pdd (413 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 8), .pdd (639 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 9), .pdd (903 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((8, 10), .pdd (120) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i0_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i0_r9 = true := by
  decide +kernel

def chain_18_P_i0_r10 : WIntervalChainRat := {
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
        Rs := [3 / 400, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400, 1 / 16],
        ds := [2249 / 10000000, 9651 / 10000000, 7309 / 5000000, 5003 / 2500000, 26683 / 10000000, 17789 / 5000000, 23719 / 5000000],
        B' := 59021 / 100,
        cert := { m := 1180, r := 21 / 50, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (127 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((1, 16), .pdd (139 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((1, 17), .dmax { m := 1293, r := 0, t := 1 }),
        ((2, 12), .pdd (63 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 13), .pdd (71 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 14), .pdd (79 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 11), .pdd (29 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 12), .pdd (333 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (751 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 9), .pdd (51 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 10), .pdd (123 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (72 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (83 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((5, 8), .pdd (94 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (237 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (287 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (337 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (193 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((6, 7), .pdd (156 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (209 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (264 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (639 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (75) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (861 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 7), .pdd (328 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 8), .pdd (439 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 9), .pdd (111) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 10), .pdd (134) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((7, 11), .pdd (158) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i0_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i0_r10 = true := by
  decide +kernel

def chain_18_P_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 88832755229384736 / 25,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 9,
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
        Rs := [11 / 2000, 69 / 4000, 103 / 4000, 137 / 4000, 173 / 4000, 21 / 400],
        ds := [1209 / 10000000, 10691 / 10000000, 7309 / 5000000, 20363 / 10000000, 27151 / 10000000, 18101 / 5000000],
        B' := 123761 / 200,
        cert := { m := 1237, r := 61 / 100, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (31 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((1, 17), .dmax { m := 1293, r := 0, t := 1 }),
        ((2, 12), .pdd (47 / 25) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 13), .pdd (217 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 14), .pdd (123 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((2, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 11), .pdd (211 / 50) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 12), .pdd (497 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 13), .pdd (573 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((3, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 9), .pdd (687 / 100) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 10), .pdd (173 / 20) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 11), .pdd (21 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 12), .pdd (62 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((4, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1293, r := 0, t := 1 }),
        ((5, 8), .pdd (121 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 9), .pdd (16) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 10), .pdd (101 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 11), .pdd (49 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 12), .pdd (144 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((5, 13), .dmax { m := 1293, r := 0, t := 1 }),
        ((6, 7), .pdd (189 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 8), .pdd (269 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 9), .pdd (357 / 10) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 10), .pdd (45) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 11), .pdd (109 / 2) { m := 1294, r := 0, t := 1 } 647 0 0 1),
        ((6, 12), .pdd (321 / 5) { m := 1294, r := 0, t := 1 } 647 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i0_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i0_r11 = true := by
  decide +kernel

private def Wlo_18_P (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_18_P (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 9

private def capsOf_18_P (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_18_w9_1

private def chainOf_18_P (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_18_P_i0_r4
  | _, 1 => chain_18_P_i0_r5
  | _, 2 => chain_18_P_i0_r6
  | _, 3 => chain_18_P_i0_r7
  | _, 4 => chain_18_P_i0_r8
  | _, 5 => chain_18_P_i0_r9
  | _, 6 => chain_18_P_i0_r10
  | _, _ => chain_18_P_i0_r11

private def ivList_18_P : List (Fin 1) := List.finRange 1

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = 18` (`k = 19`):**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_eighteen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_eighteen_W_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_eighteen_W_P primes_eighteen_W_P
    647 1 3 100 modulus_eighteen_W_P primes_eighteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_eighteen_W_P.toFinset, q) = NQ_eighteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_eighteen_W_P_eq.symm)
  have hlog_ge : (B_tgt_eighteen_W_P : ℝ) ≤ Real.log ((232792560 * NQ_eighteen_W_P : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      232792560 * NQ_eighteen_W_P ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_18_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 18) (M := 128)
    (by omega) hprev
    (D := 232792560) (N_Q := NQ_eighteen_W_P) (Q := primes_eighteen_W_P.toFinset) (facs := facsBase18)
    (tab := GcdShiftGen.dmaxTable 18) (Mn := StagedCells.sharpM_18)
    (B_tgt := B_tgt_eighteen_W_P) (B_prior := (some B_mid3_eighteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_18_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_eighteen_W_P_m3 hprev hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_18_ok sharpM_18_bound_staged
    ivList_18_P Wlo_18_P Whi_18_P capsOf_18_P (fun _ => Fin 8) chainOf_18_P
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_18_P], by norm_num [Wlo_18_P]; linarith, by norm_num [Whi_18_P]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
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
    · have hrcap : scCap18 r a ≤ (chainOf_18_P iv ⟨r - 4, by omega⟩).Dcell := by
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
      have hr_eq : (chainOf_18_P iv ⟨r - 4, by omega⟩).r = r := by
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
    · have hr_eq : (chainOf_18_P iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_18_P iv ⟨7, by omega⟩).Dcell = 34271896307633 := by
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
      · rw [show chainOf_18_P ⟨0, hiv⟩ ⟨0, hck⟩ = chain_18_P_i0_r4 from rfl]; dsimp only [chain_18_P_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2904 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨0, hiv⟩ ⟨1, hck⟩ = chain_18_P_i0_r5 from rfl]; dsimp only [chain_18_P_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (4627 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨0, hiv⟩ ⟨2, hck⟩ = chain_18_P_i0_r6 from rfl]; dsimp only [chain_18_P_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (3671 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨0, hiv⟩ ⟨3, hck⟩ = chain_18_P_i0_r7 from rfl]; dsimp only [chain_18_P_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (290) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨0, hiv⟩ ⟨4, hck⟩ = chain_18_P_i0_r8 from rfl]; dsimp only [chain_18_P_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨0, hiv⟩ ⟨5, hck⟩ = chain_18_P_i0_r9 from rfl]; dsimp only [chain_18_P_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨0, hiv⟩ ⟨6, hck⟩ = chain_18_P_i0_r10 from rfl]; dsimp only [chain_18_P_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (381 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_18_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨0, hiv⟩ ⟨7, hck⟩ = chain_18_P_i0_r11 from rfl]; dsimp only [chain_18_P_i0_r11]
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
        (by simpa [capsOf_18_P, caps_18_w9_1] using hRle) (by simpa [capsOf_18_P, caps_18_w9_1] using hcap_ne) s hs
      simpa [Whi_18_P] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_18_P_i0_r4_ok
      · exact chain_18_P_i0_r5_ok
      · exact chain_18_P_i0_r6_ok
      · exact chain_18_P_i0_r7_ok
      · exact chain_18_P_i0_r8_ok
      · exact chain_18_P_i0_r9_ok
      · exact chain_18_P_i0_r10_ok
      · exact chain_18_P_i0_r11_ok

end LonelyRunner.NineteenWCerts.TrackP
