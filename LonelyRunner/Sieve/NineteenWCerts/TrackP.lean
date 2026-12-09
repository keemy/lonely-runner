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
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 2048,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 762.0000`
- **Track `P` (pure-kernel, zero `GenumCaps`):** `113` primes `[29..677]`, `ln(D · ∏ Q) = 646.9991 > B_tgt = 622.5000` across `11` `W`-intervals.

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
  [(7, 800), (7, 400), (13, 500), (69, 2000), (173, 4000), (21, 400), (1, 16), (147, 2000), (341, 4000), (393, 4000), (453, 4000), (521, 4000), (301, 2000), (701, 4000), (83, 400), (101, 400), (0, 1)]
def caps_18_w9_1 : List ℚ := ratCapsToList caps_18_w9_1_pairs
theorem caps_18_w9_1_ok : checkRatCapsNatDyadic 18 2048 9 1 caps_18_w9_1_pairs = true := by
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
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 18) (M := 2048)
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
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w9_1_ok j hj1 hjle R hR0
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

/-! ## §3  Track `P` (Pure-Kernel, Zero `GenumCaps`, `113` primes, `B_tgt = 622.5000`) -/

def B_tgt_eighteen_W_P : ℚ := 1245 / 2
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
      623 0 0 1 modulus_eighteen_W_P = true := by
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
        Rs := [3 / 500, 13 / 1000, 9 / 500, 31 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 147 / 2000, 161 / 2000, 87 / 1000, 13 / 125, 13 / 125, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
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
        ((8, 6), .pdd (58900000) { m := 1466, r := 1 / 2, t := 4 } 734 16 462 10000),
        ((8, 7), .pdd (8910000) { m := 1466, r := 0, t := 1 } 734 0 0 1),
        ((8, 8), .pdd (2320000) { m := 1466, r := 0, t := 1 } 734 0 0 1),
        ((8, 9), .pdd (849000) { m := 1466, r := 0, t := 1 } 734 0 0 1),
        ((8, 10), .pdd (390000) { m := 1466, r := 0, t := 1 } 734 0 0 1),
        ((10, 5), .pdd (5160000000) { m := 1466, r := 1 / 2, t := 4 } 734 16 462 10000),
        ((10, 6), .pdd (300000000) { m := 1466, r := 0, t := 1 } 734 0 0 1),
        ((10, 7), .pdd (45300000) { m := 1466, r := 0, t := 1 } 734 0 0 1),
        ((10, 8), .pdd (11800000) { m := 1466, r := 0, t := 1 } 734 0 0 1)
      ]
    },
    {
      lamPrev := 251880000000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 13 / 1000, 41 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 147 / 2000, 161 / 2000, 39 / 400, 13 / 125, 13 / 125, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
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
        Rs := [13 / 2000, 13 / 1000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 161 / 2000, 393 / 4000, 13 / 125, 13 / 125, 119 / 1000, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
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
        Rs := [13 / 2000, 13 / 1000, 43 / 2000, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 13 / 125, 23 / 200, 279 / 2000, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
        ds := [1689 / 10000000, 5069 / 10000000, 2349 / 2500000, 12529 / 10000000, 8353 / 5000000, 891 / 400000, 297 / 100000, 39601 / 10000000, 26401 / 5000000, 70403 / 10000000, 93871 / 10000000, 62581 / 5000000, 166883 / 10000000, 222511 / 10000000, 172351 / 2500000, 1593407 / 10000000, 970663 / 2000000],
        B' := 70829 / 100,
        cert := { m := 1416, r := 29 / 50, t := 4 }
      },
      closures := [
        ((4, 9), .pdd (12000) { m := 1437, r := 0, t := 1 } 719 1 2 10),
        ((4, 10), .pdd (6260) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((4, 11), .pdd (3730) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((4, 12), .pdd (2450) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((4, 13), .dmax { m := 1432, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1432, r := 0, t := 1 }),
        ((9, 5), .pdd (180000000) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((9, 6), .pdd (16700000) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((9, 7), .pdd (3470000) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((9, 8), .pdd (1130000) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((9, 9), .pdd (490000) { m := 1437, r := 0, t := 1 } 719 0 0 1),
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
    623 0 0 1 modulus_eighteen_W_P primes_eighteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_eighteen_W_P.toFinset, q) = NQ_eighteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_eighteen_W_P_eq.symm)
  have hdvd : 232792560 * NQ_eighteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_18_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 18) (M := 2048)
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
      simpa [chain_18_P_m0_r0, caps_18_w9_1] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w9_1_ok j hj1 hjle R hR0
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
        Rs := [9 / 2000, 13 / 1000, 17 / 1000, 59 / 2000, 41 / 1000, 51 / 1000, 1 / 16, 147 / 2000, 161 / 2000, 177 / 2000, 13 / 125, 13 / 125, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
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
        ((8, 6), .pdd (1870000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 7), .pdd (489000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 8), .pdd (189000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 9), .pdd (93600) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((8, 10), .pdd (54400) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 5), .pdd (69200000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 6), .pdd (8980000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 7), .pdd (2340000) { m := 1432, r := 0, t := 1 } 716 0 0 1),
        ((10, 8), .pdd (908000) { m := 1432, r := 0, t := 1 } 716 0 0 1)
      ]
    },
    {
      lamPrev := 500460000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 13 / 1000, 9 / 500, 31 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 147 / 2000, 161 / 2000, 23 / 250, 13 / 125, 13 / 125, 13 / 114, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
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
        Rs := [3 / 500, 13 / 1000, 1 / 50, 33 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 147 / 2000, 161 / 2000, 393 / 4000, 13 / 125, 13 / 125, 229 / 2000, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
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
        Rs := [13 / 2000, 13 / 1000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 161 / 2000, 393 / 4000, 13 / 125, 13 / 125, 253 / 2000, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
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
        Rs := [13 / 2000, 13 / 1000, 3 / 125, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 13 / 125, 251 / 2000, 279 / 2000, 14 / 95, 15 / 76, 16 / 57, 17 / 38],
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
        ((4, 9), .pdd (9290) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((4, 10), .pdd (5000) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((4, 11), .pdd (3050) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((4, 12), .pdd (2040) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((4, 13), .dmax { m := 1428, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1428, r := 0, t := 1 }),
        ((9, 5), .pdd (108000000) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((9, 6), .pdd (11200000) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((9, 7), .pdd (2480000) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((9, 8), .pdd (848000) { m := 1431, r := 0, t := 1 } 716 0 0 1),
        ((9, 9), .pdd (381000) { m := 1431, r := 0, t := 1 } 716 0 0 1),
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
    623 0 0 1 modulus_eighteen_W_P primes_eighteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_eighteen_W_P.toFinset, q) = NQ_eighteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_eighteen_W_P_eq.symm)
  have hdvd : 232792560 * NQ_eighteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_18_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 18) (M := 2048)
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
      simpa [chain_18_P_m1_r0, caps_18_w9_1] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w9_1_ok j hj1 hjle R hR0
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
        Rs := [3 / 1000, 19 / 2000, 37 / 2000, 4 / 125, 41 / 1000, 51 / 1000, 1 / 16, 147 / 2000, 161 / 2000, 189 / 2000, 13 / 125, 13 / 125, 13 / 114],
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
        ((8, 6), .pdd (1520000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 7), .pdd (411000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 8), .pdd (163000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 9), .pdd (82200) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 10), .pdd (48500) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 5), .pdd (42200000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 6), .pdd (5780000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 7), .pdd (1570000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((10, 8), .pdd (622000) { m := 1428, r := 0, t := 1 } 714 0 0 1)
      ]
    },
    {
      lamPrev := 60192000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 19 / 2000, 37 / 2000, 13 / 400, 41 / 1000, 51 / 1000, 1 / 16, 147 / 2000, 161 / 2000, 191 / 2000, 13 / 125, 13 / 125, 13 / 114],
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
        Rs := [1 / 250, 19 / 2000, 1 / 50, 33 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 147 / 2000, 161 / 2000, 393 / 4000, 13 / 125, 13 / 125, 117 / 1000],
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
        Rs := [1 / 250, 19 / 2000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 17 / 200, 393 / 4000, 13 / 125, 213 / 2000, 67 / 500],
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
        Rs := [11 / 2000, 13 / 1000, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 453 / 4000, 521 / 4000, 279 / 2000],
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
        ((3, 11), .pdd (357) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((3, 12), .pdd (267) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((3, 13), .pdd (213) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 9), .pdd (2000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((4, 10), .pdd (1270) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((4, 11), .pdd (888) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((4, 12), .pdd (663) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((4, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((9, 5), .pdd (5310000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((9, 6), .pdd (984000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((9, 7), .pdd (323000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((9, 8), .pdd (147000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((9, 9), .pdd (81900) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((11, 4), .pdd (263000000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((11, 5), .pdd (15300000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((11, 6), .pdd (2830000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((11, 7), .pdd (931000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((12, 4), .pdd (398000000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((12, 5), .pdd (23100000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
        ((12, 6), .pdd (4280000) { m := 1400, r := 0, t := 1 } 701 0 0 1),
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
        Rs := [9 / 2000, 1 / 80, 49 / 2000, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 13 / 125, 521 / 4000],
        ds := [809 / 10000000, 5439 / 10000000, 2307 / 2000000, 15381 / 10000000, 5127 / 2500000, 5469 / 2000000, 36461 / 10000000, 9723 / 2000000, 64821 / 10000000, 86429 / 10000000, 115239 / 10000000, 245937 / 10000000],
        B' := 3303 / 5,
        cert := { m := 1321, r := 1 / 5, t := 4 }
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
        ((4, 9), .pdd (3040) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 10), .pdd (1840) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 11), .pdd (1240) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 12), .pdd (950) { m := 1412, r := 0, t := 1 } 707 0 0 1),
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
        ((8, 6), .pdd (1030000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((8, 7), .pdd (302000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((8, 8), .pdd (126000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((8, 9), .pdd (66200) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((8, 10), .pdd (40200) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((9, 5), .pdd (12500000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((9, 6), .pdd (1940000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((9, 7), .pdd (567000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((9, 8), .pdd (238000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((9, 9), .pdd (125000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((10, 5), .pdd (22000000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((10, 6), .pdd (3430000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((10, 7), .pdd (1000000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((10, 8), .pdd (421000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((11, 5), .pdd (49800000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((11, 6), .pdd (7750000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((11, 7), .pdd (2270000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((12, 4), .pdd (1250000000) { m := 1412, r := 0, t := 1 } 707 1 6 10),
        ((12, 5), .pdd (54300000) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((12, 6), .pdd (8440000) { m := 1412, r := 0, t := 1 } 707 0 0 1)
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
        Rs := [1 / 250, 19 / 2000, 43 / 2000, 33 / 1000, 83 / 2000, 21 / 400, 1 / 16, 147 / 2000, 161 / 2000, 393 / 4000, 13 / 125],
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
        ((8, 6), .pdd (1950000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 7), .pdd (509000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 8), .pdd (197000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 9), .pdd (97100) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 10), .pdd (59200) { m := 1428, r := 0, t := 1 } 714 0 0 1),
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
        Rs := [1 / 250, 19 / 2000, 43 / 2000, 33 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 147 / 2000, 161 / 2000],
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
        ((8, 6), .pdd (1520000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 7), .pdd (449000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 8), .pdd (191000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 9), .pdd (101000) { m := 1428, r := 0, t := 1 } 714 0 0 1),
        ((8, 10), .pdd (62600) { m := 1428, r := 0, t := 1 } 714 0 0 1),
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
        Rs := [13 / 2000, 17 / 1000, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000],
        ds := [1689 / 10000000, 9869 / 10000000, 7379 / 5000000, 9839 / 5000000, 13119 / 5000000, 6997 / 2000000, 46647 / 10000000, 62197 / 10000000],
        B' := 14663 / 25,
        cert := { m := 1173, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 13), .pdd (823 / 10) { m := 1392, r := 0, t := 1 } 697 1 9 10),
        ((2, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 11), .pdd (318) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((3, 12), .pdd (255) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((3, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 9), .pdd (1490) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((4, 10), .pdd (1040) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((4, 11), .pdd (792) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((4, 12), .pdd (634) { m := 1392, r := 0, t := 1 } 697 0 0 1),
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
        ((8, 6), .pdd (237000) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((8, 7), .pdd (96500) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((8, 8), .pdd (51400) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((8, 9), .pdd (32400) { m := 1392, r := 0, t := 1 } 697 0 0 1),
        ((8, 10), .pdd (22700) { m := 1392, r := 0, t := 1 } 697 0 0 1)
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
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 4983 / 2500000, 26577 / 10000000, 8859 / 2500000, 47249 / 10000000],
        B' := 14698 / 25,
        cert := { m := 1175, r := 21 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 12), .pdd (138) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((2, 13), .pdd (111) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((2, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 11), .pdd (472) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((3, 12), .pdd (364) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((3, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 9), .pdd (2430) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((4, 10), .pdd (1620) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((4, 11), .pdd (1180) { m := 1385, r := 0, t := 1 } 693 0 0 1),
        ((4, 12), .pdd (906) { m := 1385, r := 0, t := 1 } 693 0 0 1),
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
        Rs := [17 / 2000, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400],
        ds := [2889 / 10000000, 9359 / 10000000, 3697 / 2500000, 10119 / 5000000, 3373 / 1250000, 35979 / 10000000],
        B' := 61223 / 100,
        cert := { m := 1224, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((1, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 12), .pdd (331) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((2, 13), .pdd (248) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((2, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 11), .pdd (1240) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((3, 12), .pdd (875) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((3, 13), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1364, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1364, r := 0, t := 1 }),
        ((4, 9), .pdd (8160) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 10), .pdd (4750) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 11), .pdd (3090) { m := 1412, r := 0, t := 1 } 707 0 0 1),
        ((4, 12), .pdd (2180) { m := 1412, r := 0, t := 1 } 707 0 0 1),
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
    623 0 0 1 modulus_eighteen_W_P primes_eighteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_eighteen_W_P.toFinset, q) = NQ_eighteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_eighteen_W_P_eq.symm)
  have hdvd : 232792560 * NQ_eighteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_18_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 18) (M := 2048)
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
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w9_1_ok j hj1 hjle R hR0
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

def B_mid3_eighteen_W_P : ℚ := 643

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
        ((3, 15), .pdd (53 / 2) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (231 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (233 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (239 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .pdd (511 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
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
        ((2, 16), .pdd (74 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (137 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .pdd (283 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 11), .pdd (643 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (62) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (307 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1286, r := 0, t := 1 }),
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
        Rs := [1 / 342, 13 / 2000, 17 / 1000, 29 / 1000, 41 / 1000, 51 / 1000, 1 / 16, 147 / 2000, 161 / 2000, 191 / 2000, 13 / 125, 13 / 125, 47 / 400],
        ds := [3419 / 100000000, 6739 / 50000000, 80919 / 100000000, 26973 / 25000000, 8991 / 6250000, 2997 / 1562500, 51149 / 20000000, 170497 / 50000000, 454659 / 100000000, 606213 / 100000000, 161657 / 20000000, 538857 / 50000000, 179619 / 12500000],
        B' := 72771 / 100,
        cert := { m := 1455, r := 21 / 50, t := 4 }
      },
      closures := [
        ((4, 10), .pdd (352 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (331 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (316 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (62) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((8, 6), .pdd (2350) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (1770) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (1480) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (1310) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (1200) { m := 1364, r := 0, t := 1 } 682 0 0 1),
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
        Rs := [1 / 342, 1 / 125, 19 / 1000, 33 / 1000, 41 / 1000, 13 / 250, 1 / 16, 147 / 2000, 161 / 2000, 393 / 4000, 13 / 125, 209 / 2000, 263 / 2000],
        ds := [3419 / 100000000, 22177 / 100000000, 2699 / 3125000, 57579 / 50000000, 19193 / 12500000, 102363 / 50000000, 272969 / 100000000, 363959 / 100000000, 485279 / 100000000, 647039 / 100000000, 862719 / 100000000, 1150293 / 100000000, 509709 / 20000000],
        B' := 71221 / 100,
        cert := { m := 1424, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (78 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 16), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 12), .pdd (329 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (319 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .pdd (162 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 10), .pdd (723 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (667 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (627 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (607 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1286, r := 0, t := 1 }),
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
        Rs := [1 / 342, 1 / 100, 47 / 2000, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 453 / 4000, 521 / 4000, 279 / 2000],
        ds := [3419 / 100000000, 1143 / 3125000, 5691 / 5000000, 1897 / 1250000, 202347 / 100000000, 67449 / 25000000, 22483 / 6250000, 239819 / 50000000, 319759 / 50000000, 852691 / 100000000, 568461 / 50000000, 1515897 / 100000000, 505299 / 25000000],
        B' := 13699 / 20,
        cert := { m := 1369, r := 9 / 10, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (96 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 15), .pdd (191 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 16), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 11), .pdd (459 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 12), .pdd (207 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (387 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .pdd (191 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 9), .pdd (138) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 10), .pdd (117) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (103) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (463 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (433 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((5, 8), .pdd (409) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 9), .pdd (326) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (275) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (242) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (218) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .dmax { m := 1286, r := 0, t := 1 }),
        ((6, 7), .pdd (1250) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 8), .pdd (910) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 9), .pdd (727) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 10), .pdd (614) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 11), .pdd (539) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((6, 12), .pdd (486) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 5), .pdd (32300) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 6), .pdd (15500) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 7), .pdd (9730) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 8), .pdd (7110) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 9), .pdd (5670) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 4), .pdd (348000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 5), .pdd (92900) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 6), .pdd (44500) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 7), .pdd (28000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 4), .pdd (526000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 5), .pdd (140000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 6), .pdd (67300) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((13, 4), .pdd (1010000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((13, 5), .pdd (270000) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 654600000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 17 / 1000, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 453 / 4000, 521 / 4000, 301 / 2000],
        ds := [4899 / 100000000, 12341 / 12500000, 65819 / 50000000, 87759 / 50000000, 29253 / 12500000, 312033 / 100000000, 83209 / 20000000, 554727 / 100000000, 739637 / 100000000, 986183 / 100000000, 1314911 / 100000000, 350643 / 20000000, 116881 / 5000000],
        B' := 32919 / 50,
        cert := { m := 1316, r := 19 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1286, r := 0, t := 1 }),
        ((2, 13), .pdd (28) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 14), .pdd (131 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 15), .pdd (249 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 16), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 11), .pdd (983 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 12), .pdd (165 / 2) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (145 / 2) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((13, 3), .pdd (251000000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((13, 4), .pdd (7770000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((13, 5), .pdd (1290000) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 34175000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 453 / 4000, 521 / 4000, 301 / 2000],
        ds := [1531 / 5000000, 4593 / 5000000, 2627 / 2000000, 8757 / 5000000, 2919 / 1250000, 973 / 312500, 8303 / 2000000, 27677 / 5000000, 36903 / 5000000, 98409 / 10000000, 131213 / 10000000, 174951 / 10000000, 233269 / 10000000],
        B' := 32137 / 50,
        cert := { m := 1285, r := 12 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (76 / 25) { m := 1316, r := 0, t := 1 } 659 0 0 1),
        ((1, 16), .pdd (313 / 100) { m := 1316, r := 0, t := 1 } 659 0 0 1),
        ((1, 17), .dmax { m := 1286, r := 0, t := 1 }),
        ((2, 12), .pdd (843 / 100) { m := 1316, r := 0, t := 1 } 659 0 0 1),
        ((2, 13), .pdd (827 / 100) { m := 1316, r := 0, t := 1 } 659 0 0 1),
        ((2, 14), .pdd (849 / 100) { m := 1316, r := 0, t := 1 } 659 0 0 1),
        ((2, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1286, r := 0, t := 1 })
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
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 11), .pdd (547 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (283 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (294 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1286, r := 0, t := 1 }),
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
        Rs := [1 / 342, 11 / 1000, 9 / 400, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 221 / 2000, 521 / 4000],
        ds := [3419 / 100000000, 1799 / 4000000, 130839 / 100000000, 174453 / 100000000, 46521 / 20000000, 15507 / 5000000, 413521 / 100000000, 275681 / 50000000, 14703 / 2000000, 4901 / 500000, 653467 / 50000000, 950867 / 50000000],
        B' := 33109 / 50,
        cert := { m := 1324, r := 9 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (189 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 15), .pdd (187 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 16), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 11), .pdd (459 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 12), .pdd (44) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (214 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .pdd (42) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 9), .pdd (131) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 10), .pdd (111) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (981 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (94) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (457 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((5, 8), .pdd (384) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 9), .pdd (308) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (262) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (231) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (221) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .dmax { m := 1286, r := 0, t := 1 }),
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
        ((8, 6), .pdd (7560) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (4820) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (3550) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (2850) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (2420) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 5), .pdd (29200) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 6), .pdd (14200) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 7), .pdd (9060) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 8), .pdd (6680) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 9), .pdd (5370) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 5), .pdd (51600) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 6), .pdd (25100) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 7), .pdd (16000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((10, 8), .pdd (11800) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 4), .pdd (337000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 5), .pdd (92400) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 6), .pdd (45000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((11, 7), .pdd (28700) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 4), .pdd (464000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 5), .pdd (127000) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((12, 6), .pdd (61900) { m := 1364, r := 0, t := 1 } 682 0 0 1)
      ]
    },
    {
      lamPrev := 41541000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 453 / 4000, 521 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 3313 / 2500000, 1767 / 1000000, 589 / 250000, 15707 / 5000000, 20943 / 5000000, 6981 / 1250000, 14893 / 2000000, 99287 / 10000000, 132383 / 10000000, 176511 / 10000000],
        B' := 12713 / 20,
        cert := { m := 1271, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (189 / 50) { m := 1324, r := 0, t := 1 } 663 1 8 10),
        ((1, 16), .pdd (383 / 100) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((1, 17), .dmax { m := 1286, r := 0, t := 1 }),
        ((2, 12), .pdd (53 / 5) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((2, 13), .pdd (53 / 5) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((2, 14), .pdd (107 / 10) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((2, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 11), .pdd (281 / 10) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((3, 12), .pdd (28) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((3, 13), .pdd (281 / 10) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((3, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((11, 4), .pdd (57200) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((11, 5), .pdd (27200) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((11, 6), .pdd (17800) { m := 1324, r := 0, t := 1 } 663 0 0 1),
        ((11, 7), .pdd (13600) { m := 1324, r := 0, t := 1 } 663 0 0 1)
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
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 11), .pdd (229 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (246 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (105 / 2) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1286, r := 0, t := 1 }),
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
        Rs := [1 / 342, 19 / 2000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 13 / 125],
        ds := [3419 / 100000000, 8169 / 25000000, 58041 / 50000000, 154777 / 100000000, 20637 / 10000000, 275161 / 100000000, 183441 / 50000000, 61147 / 12500000, 130447 / 20000000, 869647 / 100000000, 115953 / 10000000],
        B' := 66667 / 100,
        cert := { m := 1333, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (91 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 16), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 12), .pdd (393 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (387 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .pdd (192 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 10), .pdd (909 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (873 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (851 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (839 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((5, 8), .pdd (259) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 9), .pdd (218) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (201) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (193) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (188) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .dmax { m := 1286, r := 0, t := 1 }),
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
        ((8, 6), .pdd (4480) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (3070) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (2400) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (2010) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (1860) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 5), .pdd (15600) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 6), .pdd (8420) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 7), .pdd (5780) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 8), .pdd (4510) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((9, 9), .pdd (3790) { m := 1364, r := 0, t := 1 } 682 0 0 1),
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
        Rs := [7 / 1000, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 453 / 4000],
        ds := [1959 / 10000000, 10163 / 10000000, 13551 / 10000000, 18069 / 10000000, 24093 / 10000000, 8031 / 2500000, 42833 / 10000000, 57111 / 10000000, 76149 / 10000000, 25383 / 2500000, 8461 / 625000],
        B' := 3141 / 5,
        cert := { m := 1256, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (131 / 25) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((1, 16), .pdd (261 / 50) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((1, 17), .dmax { m := 1286, r := 0, t := 1 }),
        ((2, 12), .pdd (29 / 2) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((2, 13), .pdd (71 / 5) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((2, 14), .pdd (14) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((2, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 11), .pdd (397 / 10) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((3, 12), .pdd (192 / 5) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((3, 13), .pdd (75 / 2) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((3, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 9), .pdd (113) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((4, 10), .pdd (104) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((4, 11), .pdd (987 / 10) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((4, 12), .pdd (191 / 2) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((4, 13), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((11, 4), .pdd (130000) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((11, 5), .pdd (50000) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((11, 6), .pdd (28900) { m := 1333, r := 0, t := 1 } 667 0 0 1),
        ((11, 7), .pdd (20300) { m := 1333, r := 0, t := 1 } 667 0 0 1)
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
        ((2, 16), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 13), .pdd (154 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .pdd (158 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 11), .pdd (659 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (673 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (69) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1286, r := 0, t := 1 }),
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
        Rs := [11 / 2000, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000],
        ds := [1209 / 10000000, 10413 / 10000000, 3471 / 2500000, 18513 / 10000000, 4937 / 2000000, 16457 / 5000000, 21943 / 5000000, 11703 / 2000000, 78021 / 10000000, 104029 / 10000000],
        B' := 15487 / 25,
        cert := { m := 1238, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (223 / 25) { m := 1352, r := 0, t := 1 } 677 1 7 10),
        ((1, 17), .dmax { m := 1286, r := 0, t := 1 }),
        ((2, 12), .pdd (269 / 10) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((2, 13), .pdd (25) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((2, 14), .pdd (118 / 5) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((2, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 11), .pdd (781 / 10) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((3, 12), .pdd (71) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((3, 13), .pdd (659 / 10) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((3, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 9), .pdd (257) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((4, 10), .pdd (219) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((4, 11), .pdd (194) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((4, 12), .pdd (177) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((4, 13), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((5, 8), .pdd (751) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((5, 9), .pdd (606) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((5, 10), .pdd (517) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((5, 11), .pdd (457) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((5, 12), .pdd (416) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((5, 13), .dmax { m := 1286, r := 0, t := 1 }),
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
        ((8, 6), .pdd (16700) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((8, 7), .pdd (9670) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((8, 8), .pdd (6950) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((8, 9), .pdd (5600) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((8, 10), .pdd (4780) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((9, 5), .pdd (72800) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((9, 6), .pdd (31400) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((9, 7), .pdd (18200) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((9, 8), .pdd (13100) { m := 1352, r := 0, t := 1 } 677 0 0 1),
        ((9, 9), .pdd (10500) { m := 1352, r := 0, t := 1 } 677 0 0 1),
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
        Rs := [1 / 342, 19 / 2000, 43 / 2000, 33 / 1000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 161 / 2000],
        ds := [3419 / 100000000, 8169 / 25000000, 131233 / 100000000, 87489 / 50000000, 29163 / 12500000, 311073 / 100000000, 82953 / 20000000, 553021 / 100000000, 368681 / 50000000],
        B' := 63367 / 100,
        cert := { m := 1267, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (193 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 16), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 12), .pdd (211 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (413 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .pdd (204 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 10), .pdd (989 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (472 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (457 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .pdd (179 / 2) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((5, 8), .pdd (261) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 9), .pdd (235) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (219) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (209) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (202) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .dmax { m := 1286, r := 0, t := 1 }),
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
        ((8, 6), .pdd (3680) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (2830) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (2410) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (2170) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (2030) { m := 1364, r := 0, t := 1 } 682 0 0 1),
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
        Rs := [3 / 1000, 17 / 1000, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000],
        ds := [3599 / 100000000, 110763 / 100000000, 36921 / 25000000, 12307 / 6250000, 5251 / 2000000, 350067 / 100000000, 466757 / 100000000, 622343 / 100000000],
        B' := 14984 / 25,
        cert := { m := 1198, r := 18 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1286, r := 0, t := 1 }),
        ((2, 13), .pdd (132 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 14), .pdd (124 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 15), .pdd (118 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 16), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 11), .pdd (409 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 12), .pdd (739 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (683 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 9), .pdd (275) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 10), .pdd (232) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (203) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (184) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((5, 8), .pdd (817) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 9), .pdd (648) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (546) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (479) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (433) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .dmax { m := 1286, r := 0, t := 1 }),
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
        ((8, 6), .pdd (16900) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 7), .pdd (10400) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 8), .pdd (7550) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 9), .pdd (5990) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((8, 10), .pdd (5050) { m := 1364, r := 0, t := 1 } 682 0 0 1)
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
        Rs := [13 / 2000, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16],
        ds := [1689 / 10000000, 5279 / 5000000, 3697 / 2500000, 4983 / 2500000, 26577 / 10000000, 8859 / 2500000, 47249 / 10000000],
        B' := 29601 / 50,
        cert := { m := 1184, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 16), .pdd (141 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((1, 17), .dmax { m := 1286, r := 0, t := 1 }),
        ((2, 12), .pdd (109 / 2) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 13), .pdd (477 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 14), .pdd (214 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 11), .pdd (170) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 12), .pdd (144) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (126) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 9), .pdd (672) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 10), .pdd (517) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (422) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (358) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((5, 8), .pdd (2230) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 9), .pdd (1580) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (1220) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (993) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (843) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .dmax { m := 1286, r := 0, t := 1 }),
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
        Rs := [9 / 2000, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400],
        ds := [809 / 10000000, 281 / 250000, 14987 / 10000000, 10119 / 5000000, 3373 / 1250000, 35979 / 10000000],
        B' := 15548 / 25,
        cert := { m := 1243, r := 21 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (13) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((1, 17), .dmax { m := 1286, r := 0, t := 1 }),
        ((2, 12), .pdd (409 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 13), .pdd (367 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 14), .pdd (168 / 5) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((2, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 11), .pdd (124) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 12), .pdd (108) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 13), .pdd (967 / 10) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((3, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 9), .pdd (456) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 10), .pdd (365) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 11), .pdd (307) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 12), .pdd (268) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((4, 13), .dmax { m := 1286, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1286, r := 0, t := 1 }),
        ((5, 8), .pdd (1440) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 9), .pdd (1070) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 10), .pdd (860) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 11), .pdd (724) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 12), .pdd (632) { m := 1364, r := 0, t := 1 } 682 0 0 1),
        ((5, 13), .dmax { m := 1286, r := 0, t := 1 }),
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
    623 0 0 1 modulus_eighteen_W_P primes_eighteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_eighteen_W_P.toFinset, q) = NQ_eighteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_eighteen_W_P_eq.symm)
  have hdvd : 232792560 * NQ_eighteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_18_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 18) (M := 2048)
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
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w9_1_ok j hj1 hjle R hR0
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

def caps_18_w25_16_pairs : List (ℕ × ℕ) :=
  [(7, 800), (7, 400), (13, 500), (141, 4000), (91, 2000), (113, 2000), (273, 4000), (81, 1000), (19, 200), (221, 2000), (511, 4000), (59, 400), (681, 4000), (791, 4000), (93, 400), (559, 2000), (0, 1)]
def caps_18_w25_16 : List ℚ := ratCapsToList caps_18_w25_16_pairs
theorem caps_18_w25_16_ok : checkRatCapsNatDyadic 18 2048 25 16 caps_18_w25_16_pairs = true := by
  decide +kernel

def chain_18_P_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 6210 / 11,
  Dcell := 253,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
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
        Rs := [1 / 342, 2 / 323, 21 / 2000, 21 / 1000, 29 / 1000, 41 / 1000, 51 / 1000, 23 / 400, 127 / 2000, 161 / 2000, 161 / 2000, 23 / 250, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 28761 / 100000000, 90411 / 100000000, 30137 / 25000000, 160731 / 100000000, 53577 / 25000000, 57149 / 20000000, 190497 / 50000000, 507993 / 100000000, 27093 / 4000000, 9031 / 1000000, 907909 / 50000000],
        B' := 37517 / 50,
        cert := { m := 1500, r := 17 / 25, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (39 / 40) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (229 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (11 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (157 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (949 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (49 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (351 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (283 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (893 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (117 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (837 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (107 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (271 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (871 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (3) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (761 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (263 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (181 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (817 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (23 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 936370000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 200, 27 / 1000, 73 / 2000, 101 / 2000, 121 / 2000, 127 / 2000, 161 / 2000, 83 / 1000, 13 / 125, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 2333 / 3125000, 20333 / 20000000, 67777 / 50000000, 180739 / 100000000, 120493 / 50000000, 64263 / 20000000, 21421 / 5000000, 571227 / 100000000, 761637 / 100000000, 253879 / 25000000, 677011 / 50000000],
        B' := 73489 / 100,
        cert := { m := 1469, r := 39 / 50, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (493 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (37 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (919 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (149 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (309 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (104 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (113 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (67 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (199 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (111 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (877 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (281 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (209 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (241 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (521 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (951 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (129 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (779 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (823 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (104 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (431 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 168300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 7 / 1000, 7 / 400, 63 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 161 / 2000, 83 / 1000, 13 / 125, 13 / 125, 59 / 500, 279 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 73691 / 50000000, 19651 / 10000000, 131007 / 50000000, 349353 / 100000000, 93161 / 20000000, 310537 / 50000000, 828099 / 100000000, 276033 / 25000000, 92011 / 6250000, 1107139 / 50000000],
        B' := 138949 / 200,
        cert := { m := 1389, r := 49 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (117 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (917 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (13 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (209 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (74 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (99 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (257 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (319 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (169 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (331 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (561 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (857 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (109 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (67 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (527 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (223 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (177 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (118 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (11 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (77 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (236 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (77 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (979 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (637 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1944800000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 125, 13 / 500, 141 / 4000, 91 / 2000, 113 / 2000, 273 / 4000, 81 / 1000, 19 / 200, 221 / 2000, 511 / 4000, 59 / 400, 681 / 4000],
        ds := [3419 / 100000000, 9897 / 10000000, 167983 / 100000000, 112609 / 50000000, 300291 / 100000000, 400389 / 100000000, 133463 / 25000000, 711803 / 100000000, 949071 / 100000000, 1265429 / 100000000, 1687239 / 100000000, 562413 / 25000000, 2999537 / 100000000],
        B' := 127391 / 200,
        cert := { m := 1273, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (59 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (57 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (61 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (319 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (199 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (479 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (569 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (543 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (709 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (221 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (53 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (133 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (813 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (113 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (74 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (111 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (6) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (21 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (161 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (112 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (293 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (73 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 5), .pdd (511 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (98 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (30) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (209 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (273 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (449 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (98 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (69 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (527 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (367 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (459 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (74 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (162 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (284 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (434 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (71 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (229 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (439 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 3), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (101 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (163 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (713 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 3), .pdd (151 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (133 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (427 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 3163500000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 141 / 4000, 91 / 2000, 113 / 2000, 273 / 4000, 81 / 1000, 19 / 200, 221 / 2000, 511 / 4000, 59 / 400, 681 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 22521 / 10000000, 7507 / 2500000, 20019 / 5000000, 6673 / 1250000, 71179 / 10000000, 47453 / 5000000, 63271 / 5000000, 168723 / 10000000, 56241 / 2500000, 299953 / 10000000],
        B' := 123809 / 200,
        cert := { m := 1238, r := 9 / 100, t := 2 }
      },
      closures := [
        ((1, 15), .pdd (113 / 100) { m := 1273, r := 0, t := 1 } 637 0 0 1),
        ((1, 16), .pdd (31 / 25) { m := 1273, r := 0, t := 1 } 637 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (119 / 50) { m := 1273, r := 0, t := 1 } 637 0 0 1),
        ((2, 13), .pdd (259 / 100) { m := 1273, r := 0, t := 1 } 637 0 0 1),
        ((2, 14), .pdd (291 / 100) { m := 1273, r := 0, t := 1 } 637 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i0_r4_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_16 chain_18_P_i0_r4 = true := by
  decide +kernel

def chain_18_P_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 55663200 / 4627,
  Dcell := 4295,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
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
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 13 / 400, 41 / 1000, 51 / 1000, 127 / 2000, 8 / 125, 161 / 2000, 161 / 2000, 51 / 500],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 1569343 / 100000000],
        B' := 145789 / 200,
        cert := { m := 1457, r := 89 / 100, t := 6 }
      },
      closures := [
        ((3, 14), .pdd (991 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (57 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (83 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (231 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (147 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (229 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (333 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (53 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (519 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (109 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (689 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (921 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (787 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (867 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (71 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (173 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (5 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (409 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (997 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (377 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (427 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 69237000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 41 / 2000, 33 / 1000, 43 / 1000, 113 / 2000, 8 / 125, 161 / 2000, 183 / 2000, 13 / 125, 13 / 125, 129 / 1000],
        ds := [3419 / 100000000, 28977 / 100000000, 58091 / 50000000, 15491 / 10000000, 206547 / 100000000, 275397 / 100000000, 367197 / 100000000, 489597 / 100000000, 652797 / 100000000, 870397 / 100000000, 116053 / 10000000, 2329767 / 100000000],
        B' := 67393 / 100,
        cert := { m := 1347, r := 43 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (29 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (943 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (81 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (199 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (39 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (13 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (223 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (311 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (87 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (581 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (441 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (169 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (14 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (421 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (147 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (823 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (431 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (162 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (973 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (331 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (633 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (21 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (79 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (643 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (102 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (123 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (58 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (223 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (102 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (321 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (153 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (231 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 153330000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 7 / 400, 13 / 500, 141 / 4000, 91 / 2000, 113 / 2000, 273 / 4000, 81 / 1000, 19 / 200, 221 / 2000, 511 / 4000, 59 / 400],
        ds := [1439 / 10000000, 1351 / 1250000, 3697 / 2500000, 1133 / 500000, 3803 / 1250000, 20283 / 5000000, 54089 / 10000000, 72119 / 10000000, 96159 / 10000000, 128213 / 10000000, 170951 / 10000000, 45587 / 2000000],
        B' := 12387 / 20,
        cert := { m := 1238, r := 7 / 10, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (969 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (54 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (151 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (183 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (108 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (513 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (311 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (73 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (883 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (52 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (897 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (69 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (81 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (98 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((7, 6), .pdd (91 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (273 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (37) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (47) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (57) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (669 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 5), .pdd (97 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (34) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (509 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (69) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (877 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (106) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (341 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (597 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (447 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (121) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (154) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (122 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (281 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (492 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (147) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (188 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (434 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (152) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (228) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 3), .pdd (53 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (537 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (124) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (217) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i0_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_16 chain_18_P_i0_r5 = true := by
  decide +kernel

def chain_18_P_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 946144800 / 3671,
  Dcell := 73005,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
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
        Rs := [1 / 342, 2 / 323, 29 / 2000, 1 / 40, 33 / 1000, 17 / 400, 51 / 1000, 127 / 2000, 157 / 2000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 68757 / 100000000, 128769 / 100000000, 171693 / 100000000, 57231 / 25000000, 19077 / 6250000, 6359 / 1562500, 108527 / 20000000, 361757 / 50000000, 489951 / 50000000],
        B' := 17339 / 25,
        cert := { m := 1387, r := 3 / 25, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (187 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (467 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (337 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (119 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (899 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (301 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (487 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (73 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (199 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (379 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (167 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (343 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (107 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (64 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (146 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (111 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (701 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (16) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (191 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1077600000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 13 / 500, 141 / 4000, 91 / 2000, 113 / 2000, 273 / 4000, 81 / 1000, 19 / 200, 221 / 2000, 511 / 4000],
        ds := [3599 / 100000000, 27997 / 25000000, 4837 / 3125000, 113301 / 50000000, 309653 / 100000000, 412871 / 100000000, 110099 / 20000000, 366997 / 50000000, 978659 / 100000000, 1304879 / 100000000, 1739839 / 100000000],
        B' := 62353 / 100,
        cert := { m := 1247, r := 3 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (191 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (42 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (217 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (16 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (56 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (31 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (103 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (131 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (161 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (88 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (497 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (172 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (183 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (58 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (19 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (184 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (52 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (72 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (191 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (243 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (21 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (469 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (29 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (41 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (142 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (377 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 5), .pdd (109 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (979 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (271 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (191 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (53) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (153 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (86 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (307 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (238 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (671 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (94 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (63 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (283 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (507 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (157 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (581 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (39 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (219 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (783 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 449950000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 141 / 4000, 91 / 2000, 113 / 2000, 273 / 4000, 81 / 1000, 19 / 200, 221 / 2000, 511 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 1133 / 500000, 7741 / 2500000, 20643 / 5000000, 6881 / 1250000, 36699 / 5000000, 19573 / 2000000, 130487 / 10000000, 173983 / 10000000],
        B' := 30323 / 50,
        cert := { m := 1212, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (653 / 1000) { m := 1247, r := 0, t := 1 } 624 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (57 / 50) { m := 1247, r := 0, t := 1 } 624 0 0 1),
        ((2, 13), .pdd (137 / 100) { m := 1247, r := 0, t := 1 } 624 0 0 1),
        ((2, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i0_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_16 chain_18_P_i0_r6 = true := by
  decide +kernel

def chain_18_P_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 804220488 / 145,
  Dcell := 1241081,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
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
        Rs := [1 / 342, 7 / 1000, 7 / 400, 57 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 73 / 1000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 88557 / 50000000, 236153 / 100000000, 314871 / 100000000, 104957 / 25000000, 559771 / 100000000, 373181 / 50000000, 19903 / 2000000],
        B' := 65309 / 100,
        cert := { m := 1306, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (197 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (207 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (459 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (88 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (109 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (91 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (277 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (79 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (134 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (98 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (299 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (447 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (149 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (859 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (227 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (99 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (467 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (207 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (829 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (321 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (212 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 9486600000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 141 / 4000, 91 / 2000, 113 / 2000, 273 / 4000, 81 / 1000, 19 / 200, 221 / 2000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 1133 / 500000, 31657 / 10000000, 4221 / 1000000, 56281 / 10000000, 37521 / 5000000, 100057 / 10000000, 13341 / 1000000],
        B' := 29821 / 50,
        cert := { m := 1192, r := 21 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (141 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (63 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (87 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (327 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (186 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (208 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (79 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (18) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (101 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (126 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (151 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (351 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (399 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (33) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (423 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (263 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (63) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (366 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (833 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (252 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (653 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (167 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (104) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (145) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 5), .pdd (659 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (941 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (122) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (156) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (194) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (232) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (116) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (165) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (214) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (274) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (341) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (112) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (191) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (272) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (352) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (451) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i0_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_16 chain_18_P_i0_r7 = true := by
  decide +kernel

def chain_18_P_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 352035914400 / 2281,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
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
        Rs := [1 / 342, 11 / 1000, 23 / 1000, 69 / 2000, 91 / 2000, 113 / 2000, 273 / 4000, 161 / 2000, 19 / 200],
        ds := [3419 / 100000000, 1799 / 4000000, 163183 / 100000000, 245241 / 100000000, 81747 / 25000000, 27249 / 6250000, 581313 / 100000000, 193771 / 25000000, 516723 / 50000000],
        B' := 122121 / 200,
        cert := { m := 1221, r := 21 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (929 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (163 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 9), .pdd (23 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (71 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (89 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (223 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (29 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (153 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (219 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (148 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (767 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (61 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (121 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (207 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (639 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (457 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (62 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (97 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (241 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (239 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (409 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (63 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (181 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (46 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (457 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (907 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (31 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (24) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (467 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (159 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (197 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (157 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (134 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i0_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_16 chain_18_P_i0_r8 = true := by
  decide +kernel

def chain_18_P_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 9974350821600 / 2977,
  Dcell := 461775501,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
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
        Rs := [7 / 2000, 17 / 1000, 13 / 500, 141 / 4000, 91 / 2000, 113 / 2000, 273 / 4000, 81 / 1000],
        ds := [4899 / 100000000, 3459 / 3125000, 4837 / 3125000, 113301 / 50000000, 328189 / 100000000, 218793 / 50000000, 583449 / 100000000, 777933 / 100000000],
        B' := 58687 / 100,
        cert := { m := 1173, r := 37 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (481 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (28 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (39 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (179 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (123 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (113 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (571 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (349 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (363 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (547 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (763 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (101 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (127 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (449 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (379 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (159 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (21) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (53 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (89 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (222 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (15) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (113 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (63 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (83 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 5), .pdd (317 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (83 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (83 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (279 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (421 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (587 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i0_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_16 chain_18_P_i0_r9 = true := by
  decide +kernel

def chain_18_P_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 142306780409280 / 127,
  Dcell := 16470692177,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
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
        Rs := [3 / 400, 7 / 400, 13 / 500, 141 / 4000, 91 / 2000, 113 / 2000, 273 / 4000],
        ds := [2249 / 10000000, 9999 / 10000000, 3697 / 2500000, 1133 / 500000, 2069 / 625000, 22179 / 5000000, 7393 / 1250000],
        B' := 14569 / 25,
        cert := { m := 1165, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (961 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (59 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (7 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (58 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (261 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (463 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (537 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (603 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (769 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (941 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (497 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (67 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (171 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (209 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (124 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (207 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (28) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (357 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (218 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (259 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (17) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (281 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (41) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (553 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (141 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (863 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i0_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_16 chain_18_P_i0_r10 = true := by
  decide +kernel

def chain_18_P_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 88832755229384736 / 25,
  Dcell := 34271896307633,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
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
        Rs := [11 / 2000, 7 / 400, 13 / 500, 141 / 4000, 91 / 2000, 113 / 2000],
        ds := [1209 / 10000000, 5519 / 5000000, 3697 / 2500000, 1133 / 500000, 2069 / 625000, 359 / 80000],
        B' := 122747 / 200,
        cert := { m := 1227, r := 47 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (479 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (131 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (31 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (103 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (283 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (477 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (102 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (541 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (171 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (417 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (99 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (641 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (907 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (76 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (43 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (67 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (189 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (251 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (317 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (387 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i0_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_16 chain_18_P_i0_r11 = true := by
  decide +kernel

def caps_18_w29_16_pairs : List (ℕ × ℕ) :=
  [(7, 800), (7, 400), (13, 500), (7, 200), (181, 4000), (7, 125), (27, 400), (321, 4000), (47, 500), (437, 4000), (101, 800), (291, 2000), (673, 4000), (781, 4000), (919, 4000), (221, 800), (0, 1)]
def caps_18_w29_16 : List ℚ := ratCapsToList caps_18_w29_16_pairs
theorem caps_18_w29_16_ok : checkRatCapsNatDyadic 18 2048 29 16 caps_18_w29_16_pairs = true := by
  decide +kernel

def chain_18_P_i1_r4 : WIntervalChainRat := {
  r := 4,
  X := 5464800 / 10397,
  Dcell := 253,
  W_lo := 25 / 16,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133, 13 / 114],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000, 389029 / 20000000],
    B' := 77509 / 100,
    cert := { m := 1550, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 15733000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 21 / 2000, 21 / 1000, 29 / 1000, 41 / 1000, 51 / 1000, 23 / 400, 127 / 2000, 161 / 2000, 161 / 2000, 23 / 250, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 28761 / 100000000, 90411 / 100000000, 30137 / 25000000, 160731 / 100000000, 53577 / 25000000, 57149 / 20000000, 190497 / 50000000, 507993 / 100000000, 27093 / 4000000, 9031 / 1000000, 907909 / 50000000],
        B' := 149939 / 200,
        cert := { m := 1499, r := 39 / 100, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (39 / 40) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (229 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (11 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (157 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (949 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (49 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (351 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (283 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (893 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (117 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (837 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (107 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (271 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (871 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (3) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (761 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (263 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (181 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (817 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (23 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 936370000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 200, 27 / 1000, 73 / 2000, 101 / 2000, 121 / 2000, 127 / 2000, 161 / 2000, 83 / 1000, 13 / 125, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 2333 / 3125000, 20333 / 20000000, 67777 / 50000000, 180739 / 100000000, 120493 / 50000000, 64263 / 20000000, 21421 / 5000000, 571227 / 100000000, 761637 / 100000000, 253879 / 25000000, 677011 / 50000000],
        B' := 2937 / 4,
        cert := { m := 1468, r := 1 / 2, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (493 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (37 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (919 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (149 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (309 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (104 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (113 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (67 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (199 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (111 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (877 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (281 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (209 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (241 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (521 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (951 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (129 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (779 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (823 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (104 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (431 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 168300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 7 / 1000, 7 / 400, 63 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 321 / 4000, 83 / 1000, 13 / 125, 13 / 125, 59 / 500, 279 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 73691 / 50000000, 19651 / 10000000, 131007 / 50000000, 349353 / 100000000, 93161 / 20000000, 310537 / 50000000, 828099 / 100000000, 276033 / 25000000, 92011 / 6250000, 1107139 / 50000000],
        B' := 138821 / 200,
        cert := { m := 1388, r := 21 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (117 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (917 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (13 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (209 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (74 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (99 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (257 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (319 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (169 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (331 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (561 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (857 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (11 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (531 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (9) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (137 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (177 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (118 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (11 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (77 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (236 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (77 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (979 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (637 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1944800000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 125, 13 / 500, 7 / 200, 181 / 4000, 7 / 125, 27 / 400, 321 / 4000, 47 / 500, 437 / 4000, 101 / 800, 291 / 2000, 673 / 4000],
        ds := [3419 / 100000000, 9897 / 10000000, 164919 / 100000000, 54973 / 25000000, 29319 / 10000000, 390921 / 100000000, 521229 / 100000000, 694973 / 100000000, 926631 / 100000000, 1235509 / 100000000, 823673 / 50000000, 1098231 / 50000000, 366077 / 12500000],
        B' := 63863 / 100,
        cert := { m := 1277, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (59 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (57 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (247 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (161 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (201 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (483 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (287 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (393 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (137 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (179 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (223 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (271 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (829 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (151 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (94 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (113 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (154 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (33 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (23) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (301 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (75 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (232 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (203 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (178 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (272 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (759 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (239 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (337 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (591 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (903 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (743 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (239 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (262 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (459 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 3), .pdd (61 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (69 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (151 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 3), .pdd (159 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (14) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (451 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 4093400000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 7 / 200, 181 / 4000, 7 / 125, 27 / 400, 321 / 4000, 47 / 500, 437 / 4000, 101 / 800, 291 / 2000, 673 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 21957 / 10000000, 2931 / 1000000, 39081 / 10000000, 52109 / 10000000, 69479 / 10000000, 92639 / 10000000, 123519 / 10000000, 41173 / 2500000, 21959 / 1000000, 292787 / 10000000],
        B' := 62059 / 100,
        cert := { m := 1241, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (6 / 5) { m := 1277, r := 0, t := 1 } 639 0 0 1),
        ((1, 16), .pdd (131 / 100) { m := 1277, r := 0, t := 1 } 639 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (129 / 50) { m := 1277, r := 0, t := 1 } 639 0 0 1),
        ((2, 13), .pdd (279 / 100) { m := 1277, r := 0, t := 1 } 639 0 0 1),
        ((2, 14), .pdd (311 / 100) { m := 1277, r := 0, t := 1 } 639 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i1_r4_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w29_16 chain_18_P_i1_r4 = true := by
  decide +kernel

def chain_18_P_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 55663200 / 4627,
  Dcell := 4295,
  W_lo := 25 / 16,
  W_hi := 29 / 16,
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
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 13 / 400, 41 / 1000, 51 / 1000, 127 / 2000, 8 / 125, 161 / 2000, 161 / 2000, 51 / 500],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 1569343 / 100000000],
        B' := 145789 / 200,
        cert := { m := 1457, r := 89 / 100, t := 6 }
      },
      closures := [
        ((3, 14), .pdd (991 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (57 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (83 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (231 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (147 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (229 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (333 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (53 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (519 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (109 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (689 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (921 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (787 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (867 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (71 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (173 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (5 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (409 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (997 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (377 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (427 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 69237000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 41 / 2000, 33 / 1000, 43 / 1000, 7 / 125, 8 / 125, 321 / 4000, 183 / 2000, 13 / 125, 13 / 125, 129 / 1000],
        ds := [3419 / 100000000, 28977 / 100000000, 58091 / 50000000, 15491 / 10000000, 206547 / 100000000, 275397 / 100000000, 367197 / 100000000, 489597 / 100000000, 652797 / 100000000, 870397 / 100000000, 116053 / 10000000, 2329767 / 100000000],
        B' := 67393 / 100,
        cert := { m := 1347, r := 43 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (29 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (943 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (81 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (199 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (39 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (13 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (223 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (311 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (87 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (581 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (449 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (43 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (57 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (429 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (599 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (419 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (431 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (162 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (973 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (141 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (167 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (639 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (53 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (159 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (643 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (102 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (123 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (58 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (223 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (102 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (321 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (153 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (231 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 153330000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 7 / 400, 13 / 500, 7 / 200, 181 / 4000, 7 / 125, 27 / 400, 321 / 4000, 47 / 500, 437 / 4000, 101 / 800, 291 / 2000],
        ds := [1439 / 10000000, 1351 / 1250000, 3697 / 2500000, 21957 / 10000000, 29581 / 10000000, 19721 / 5000000, 5259 / 1000000, 70121 / 10000000, 18699 / 2000000, 6233 / 500000, 83107 / 5000000, 221619 / 10000000],
        B' := 124331 / 200,
        cert := { m := 1243, r := 31 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (969 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (54 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (151 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (183 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (108 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (259 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (157 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (737 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (891 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (21 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (453 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (14) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (82 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (99 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((7, 6), .pdd (187 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (28) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (38) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (483 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (293 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (687 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (353 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (617 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (462 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (159) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (253 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (117 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (102) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (153) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (208) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (197 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (909 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (159) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (238) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 3), .pdd (113 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (284 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (131) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (230) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i1_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w29_16 chain_18_P_i1_r5 = true := by
  decide +kernel

def chain_18_P_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 946144800 / 3671,
  Dcell := 73005,
  W_lo := 25 / 16,
  W_hi := 29 / 16,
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
        Rs := [1 / 342, 2 / 323, 29 / 2000, 1 / 40, 33 / 1000, 17 / 400, 51 / 1000, 127 / 2000, 157 / 2000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 68757 / 100000000, 128769 / 100000000, 171693 / 100000000, 57231 / 25000000, 19077 / 6250000, 6359 / 1562500, 108527 / 20000000, 361757 / 50000000, 489951 / 50000000],
        B' := 17339 / 25,
        cert := { m := 1387, r := 3 / 25, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (187 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (467 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (337 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (119 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (899 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (301 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (487 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (73 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (199 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (379 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (167 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (343 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (107 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (64 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (146 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (111 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (701 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (16) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (191 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1077600000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 13 / 500, 7 / 200, 181 / 4000, 7 / 125, 27 / 400, 321 / 4000, 47 / 500, 437 / 4000, 101 / 800],
        ds := [3599 / 100000000, 27997 / 25000000, 4837 / 3125000, 109789 / 50000000, 75547 / 25000000, 201459 / 50000000, 21489 / 4000000, 716301 / 100000000, 238767 / 25000000, 50937 / 4000000, 1697901 / 100000000],
        B' := 125071 / 200,
        cert := { m := 1250, r := 71 / 100, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (191 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (42 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (217 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (16 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (313 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (104 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (529 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (651 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (89 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (251 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (139 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (923 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (117 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (121 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (15 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (53 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (73 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (39 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (247 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (539 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (241 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (149 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (211 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (146 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (194 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (18) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (279 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (196 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (543 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (791 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (89 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (159 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (493 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (347 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (391 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (131 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (59 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (527 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (817 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (152 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (102 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (229 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (819 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 550840000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 7 / 200, 181 / 4000, 7 / 125, 27 / 400, 321 / 4000, 47 / 500, 437 / 4000, 101 / 800],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 21957 / 10000000, 30217 / 10000000, 4029 / 1000000, 53721 / 10000000, 71629 / 10000000, 47753 / 5000000, 63671 / 5000000, 16979 / 1000000],
        B' := 15207 / 25,
        cert := { m := 1216, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (711 / 1000) { m := 1250, r := 0, t := 1 } 626 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (127 / 100) { m := 1250, r := 0, t := 1 } 626 0 0 1),
        ((2, 13), .pdd (38 / 25) { m := 1250, r := 0, t := 1 } 626 0 0 1),
        ((2, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i1_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w29_16 chain_18_P_i1_r6 = true := by
  decide +kernel

def chain_18_P_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 804220488 / 145,
  Dcell := 1241081,
  W_lo := 25 / 16,
  W_hi := 29 / 16,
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
        Rs := [1 / 342, 7 / 1000, 7 / 400, 57 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 73 / 1000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 88557 / 50000000, 236153 / 100000000, 314871 / 100000000, 104957 / 25000000, 559771 / 100000000, 373181 / 50000000, 19903 / 2000000],
        B' := 65309 / 100,
        cert := { m := 1306, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (197 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (207 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (459 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (88 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (109 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (91 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (277 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (79 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (134 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (98 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (299 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (447 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (149 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (859 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (227 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (99 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (467 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (207 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (829 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (321 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (212 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 9486600000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 7 / 200, 181 / 4000, 7 / 125, 27 / 400, 321 / 4000, 47 / 500, 437 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 21957 / 10000000, 6183 / 2000000, 41221 / 10000000, 27481 / 5000000, 73283 / 10000000, 97711 / 10000000, 65141 / 5000000],
        B' := 119597 / 200,
        cert := { m := 1195, r := 97 / 100, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (141 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (63 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (87 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (327 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (186 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (208 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (137 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (159 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (181 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (102 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (51 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (61 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (177 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (403 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (168 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (43) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (268 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (321 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (373 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (424 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (259 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (671 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (429 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (107) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (128) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (149) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (483 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (160) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (199) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (238) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (120) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (171) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (221) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (283) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (352) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (117) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (198) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (283) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (367) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (469) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i1_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w29_16 chain_18_P_i1_r7 = true := by
  decide +kernel

def chain_18_P_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 352035914400 / 2281,
  Dcell := 27163265,
  W_lo := 25 / 16,
  W_hi := 29 / 16,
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
        Rs := [1 / 342, 11 / 1000, 23 / 1000, 69 / 2000, 181 / 4000, 7 / 125, 27 / 400, 321 / 4000, 47 / 500],
        ds := [3419 / 100000000, 1799 / 4000000, 163183 / 100000000, 29973 / 12500000, 319713 / 100000000, 85257 / 20000000, 568381 / 100000000, 378921 / 50000000, 126307 / 12500000],
        B' := 30591 / 50,
        cert := { m := 1223, r := 16 / 25, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (929 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (163 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 9), .pdd (23 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (71 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (89 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (223 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (117 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (309 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (221 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (299 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (31 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (123 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (211 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (651 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (233 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (63 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (997 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (247 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (491 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (841 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (13) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (93 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (93 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (461 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (183 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (157 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (121 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (483 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (329 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (163 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (81 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (277 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i1_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w29_16 chain_18_P_i1_r8 = true := by
  decide +kernel

def chain_18_P_i1_r9 : WIntervalChainRat := {
  r := 9,
  X := 9974350821600 / 2977,
  Dcell := 461775501,
  W_lo := 25 / 16,
  W_hi := 29 / 16,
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
        Rs := [7 / 2000, 17 / 1000, 13 / 500, 7 / 200, 181 / 4000, 7 / 125, 27 / 400, 321 / 4000],
        ds := [4899 / 100000000, 3459 / 3125000, 4837 / 3125000, 109789 / 50000000, 32181 / 10000000, 429081 / 100000000, 572109 / 100000000, 190703 / 25000000],
        B' := 29393 / 50,
        cert := { m := 1175, r := 18 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (481 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (28 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (39 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (179 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (347 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (457 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (577 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (141 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (183 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (553 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (77 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (101 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (64 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (229 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (193 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (58 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (81 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (107 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (27) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (457 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (228 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (116 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (323 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (213 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (851 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (17) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (287 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (216 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (603 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i1_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w29_16 chain_18_P_i1_r9 = true := by
  decide +kernel

def chain_18_P_i1_r10 : WIntervalChainRat := {
  r := 10,
  X := 118588983674400 / 277,
  Dcell := 16470692177,
  W_lo := 25 / 16,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000],
    B' := 17104 / 25,
    cert := { m := 1368, r := 8 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 51484000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 7 / 400, 13 / 500, 7 / 200, 181 / 4000, 7 / 125, 27 / 400],
        ds := [2249 / 10000000, 9999 / 10000000, 3697 / 2500000, 21957 / 10000000, 4051 / 1250000, 43211 / 10000000, 11523 / 2000000],
        B' := 115009 / 200,
        cert := { m := 1150, r := 9 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (961 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (59 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (7 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (58 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (261 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (463 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (537 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (609 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (777 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (951 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (113 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (27 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (86 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (211 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (251 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (29 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (211 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (57 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (363 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (89 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (264 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (144 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (421 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (284 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (362 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (443 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i1_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w29_16 chain_18_P_i1_r10 = true := by
  decide +kernel

def chain_18_P_i1_r11 : WIntervalChainRat := {
  r := 11,
  X := 1480545920489745600 / 1091,
  Dcell := 34271896307633,
  W_lo := 25 / 16,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000],
    B' := 139527 / 200,
    cert := { m := 1395, r := 27 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 151050000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 7 / 400, 13 / 500, 7 / 200, 181 / 4000, 7 / 125],
        ds := [1209 / 10000000, 5519 / 5000000, 3697 / 2500000, 21957 / 10000000, 8189 / 2500000, 1747 / 400000],
        B' := 121139 / 200,
        cert := { m := 1211, r := 39 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (479 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (131 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (31 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (103 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (283 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (477 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (103 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (547 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (691 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (421 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (647 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (229 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (153 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (187 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (219 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (193 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (128 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (323 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (197 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i1_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w29_16 chain_18_P_i1_r11 = true := by
  decide +kernel

def caps_18_w33_16_pairs : List (ℕ × ℕ) :=
  [(7, 800), (7, 400), (13, 500), (139, 4000), (179, 4000), (111, 2000), (67, 1000), (159, 2000), (93, 1000), (27, 250), (499, 4000), (18, 125), (133, 800), (773, 4000), (909, 4000), (547, 2000), (0, 1)]
def caps_18_w33_16 : List ℚ := ratCapsToList caps_18_w33_16_pairs
theorem caps_18_w33_16_ok : checkRatCapsNatDyadic 18 2048 33 16 caps_18_w33_16_pairs = true := by
  decide +kernel

def chain_18_P_i2_r4 : WIntervalChainRat := {
  r := 4,
  X := 32788800 / 73151,
  Dcell := 253,
  W_lo := 29 / 16,
  W_hi := 33 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133, 13 / 114],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000, 389029 / 20000000],
    B' := 154731 / 200,
    cert := { m := 1547, r := 31 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 15733000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 21 / 2000, 21 / 1000, 29 / 1000, 41 / 1000, 51 / 1000, 23 / 400, 127 / 2000, 161 / 2000, 161 / 2000, 23 / 250, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 28761 / 100000000, 90411 / 100000000, 30137 / 25000000, 160731 / 100000000, 53577 / 25000000, 57149 / 20000000, 190497 / 50000000, 507993 / 100000000, 27093 / 4000000, 9031 / 1000000, 907909 / 50000000],
        B' := 37413 / 50,
        cert := { m := 1496, r := 13 / 25, t := 6 }
      },
      closures := [
        ((3, 14), .pdd (39 / 40) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (229 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (11 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (157 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (949 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (49 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (351 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (283 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (893 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (117 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (837 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (107 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (271 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (871 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (3) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (761 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (263 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (181 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (817 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (23 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 936370000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 200, 27 / 1000, 73 / 2000, 101 / 2000, 121 / 2000, 127 / 2000, 161 / 2000, 83 / 1000, 13 / 125, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 2333 / 3125000, 20333 / 20000000, 67777 / 50000000, 180739 / 100000000, 120493 / 50000000, 64263 / 20000000, 21421 / 5000000, 571227 / 100000000, 761637 / 100000000, 253879 / 25000000, 677011 / 50000000],
        B' := 146563 / 200,
        cert := { m := 1465, r := 63 / 100, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (493 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (37 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (919 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (149 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (309 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (104 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (113 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (67 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (199 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (111 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (877 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (281 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (209 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (241 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (521 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (951 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (129 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (779 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (823 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (104 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (431 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 168300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 7 / 1000, 7 / 400, 63 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 159 / 2000, 83 / 1000, 13 / 125, 13 / 125, 59 / 500, 279 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 73691 / 50000000, 19651 / 10000000, 131007 / 50000000, 349353 / 100000000, 93161 / 20000000, 310537 / 50000000, 828099 / 100000000, 276033 / 25000000, 92011 / 6250000, 1107139 / 50000000],
        B' := 69267 / 100,
        cert := { m := 1385, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (117 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (917 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (13 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (209 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (74 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (99 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (257 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (319 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (169 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (331 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (561 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (857 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (113 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (139 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (273 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (231 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (141 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (177 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (118 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (11 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (77 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (236 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (77 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (979 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (637 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1944800000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 125, 13 / 500, 139 / 4000, 179 / 4000, 111 / 2000, 67 / 1000, 159 / 2000, 93 / 1000, 27 / 250, 499 / 4000, 18 / 125, 133 / 800],
        ds := [3419 / 100000000, 9897 / 10000000, 80493 / 50000000, 214649 / 100000000, 286199 / 100000000, 381599 / 100000000, 508799 / 100000000, 678399 / 100000000, 904533 / 100000000, 301511 / 25000000, 1608059 / 100000000, 2144079 / 100000000, 2858773 / 100000000],
        B' := 63959 / 100,
        cert := { m := 1279, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (59 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (57 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (163 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (203 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (122 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (29 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (401 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (559 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (73 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (91 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (138 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (211 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (59 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (96 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (23) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (627 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (11) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (84 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (117 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (153 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (191 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (21) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (184 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (563 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (157 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (249 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (16) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (351 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (123 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (94) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (389 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (251 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (274 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (481 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 3), .pdd (127 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (361 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (789 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 3), .pdd (42 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (74 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (238 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 5338100000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 139 / 4000, 179 / 4000, 111 / 2000, 67 / 1000, 159 / 2000, 93 / 1000, 27 / 250, 499 / 4000, 18 / 125, 133 / 800],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 1063 / 500000, 5721 / 2000000, 38141 / 10000000, 10171 / 2000000, 67807 / 10000000, 9041 / 1000000, 120547 / 10000000, 16073 / 1000000, 214307 / 10000000, 285743 / 10000000],
        B' := 31071 / 50,
        cert := { m := 1242, r := 21 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (121 / 100) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((1, 16), .pdd (133 / 100) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (261 / 100) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 13), .pdd (283 / 100) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 14), .pdd (63 / 20) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i2_r4_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w33_16 chain_18_P_i2_r4 = true := by
  decide +kernel

def chain_18_P_i2_r5 : WIntervalChainRat := {
  r := 5,
  X := 556632000 / 48011,
  Dcell := 4295,
  W_lo := 29 / 16,
  W_hi := 33 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 30699 / 40,
    cert := { m := 1534, r := 19 / 20, t := 6 }
  },
  steps := [
    {
      lamPrev := 5195100000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 13 / 400, 41 / 1000, 51 / 1000, 127 / 2000, 8 / 125, 161 / 2000, 161 / 2000, 51 / 500],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 1569343 / 100000000],
        B' := 72861 / 100,
        cert := { m := 1457, r := 11 / 50, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (991 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (57 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (83 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (231 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (147 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (229 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (333 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (53 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (519 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (109 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (689 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (921 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (787 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (867 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (71 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (173 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (5 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (409 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (997 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (377 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (427 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 69237000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 41 / 2000, 33 / 1000, 43 / 1000, 111 / 2000, 8 / 125, 159 / 2000, 183 / 2000, 13 / 125, 13 / 125, 129 / 1000],
        ds := [3419 / 100000000, 28977 / 100000000, 58091 / 50000000, 15491 / 10000000, 206547 / 100000000, 275397 / 100000000, 367197 / 100000000, 489597 / 100000000, 652797 / 100000000, 870397 / 100000000, 116053 / 10000000, 2329767 / 100000000],
        B' := 134719 / 200,
        cert := { m := 1347, r := 19 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (29 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (943 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (81 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (199 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (39 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (13 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (223 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (311 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (87 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (581 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (229 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (7 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (291 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (437 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (61 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (427 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (431 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (162 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (973 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (343 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (164 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (163 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (643 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (102 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (123 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (58 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (223 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (102 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (321 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (153 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (231 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 153330000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 7 / 400, 13 / 500, 139 / 4000, 179 / 4000, 111 / 2000, 67 / 1000, 159 / 2000, 93 / 1000, 27 / 250, 499 / 4000, 18 / 125],
        ds := [1439 / 10000000, 1351 / 1250000, 3697 / 2500000, 1063 / 500000, 28963 / 10000000, 19309 / 5000000, 51491 / 10000000, 13731 / 2000000, 91541 / 10000000, 24411 / 2000000, 162741 / 10000000, 54247 / 2500000],
        B' := 124627 / 200,
        cert := { m := 1246, r := 27 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (969 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (54 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (151 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (183 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (108 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (523 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (127 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (149 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (9) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (53 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (923 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (117 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (167 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (101 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((7, 6), .pdd (191 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (57 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (387 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (246 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (597 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (70) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (73 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (639 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (478 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (130) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (165) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (132 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (609 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (107) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (160) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (217) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (206 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (476 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (167) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (249) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 3), .pdd (59 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (297 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (137) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (240) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 563050000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 139 / 4000, 179 / 4000, 111 / 2000, 67 / 1000, 159 / 2000, 93 / 1000, 27 / 250, 499 / 4000, 18 / 125],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 1063 / 500000, 28963 / 10000000, 19309 / 5000000, 51491 / 10000000, 13731 / 2000000, 91541 / 10000000, 24411 / 2000000, 162741 / 10000000, 54247 / 2500000],
        B' := 3089 / 5,
        cert := { m := 1235, r := 3 / 5, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (611 / 1000) { m := 1246, r := 0, t := 1 } 624 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i2_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w33_16 chain_18_P_i2_r5 = true := by
  decide +kernel

def chain_18_P_i2_r6 : WIntervalChainRat := {
  r := 6,
  X := 946144800 / 3671,
  Dcell := 73005,
  W_lo := 29 / 16,
  W_hi := 33 / 16,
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
        Rs := [1 / 342, 2 / 323, 29 / 2000, 1 / 40, 33 / 1000, 17 / 400, 51 / 1000, 127 / 2000, 157 / 2000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 68757 / 100000000, 128769 / 100000000, 171693 / 100000000, 57231 / 25000000, 19077 / 6250000, 6359 / 1562500, 108527 / 20000000, 361757 / 50000000, 489951 / 50000000],
        B' := 17339 / 25,
        cert := { m := 1387, r := 3 / 25, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (187 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (467 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (337 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (119 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (899 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (301 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (487 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (73 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (199 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (379 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (167 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (343 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (107 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (64 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (146 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (111 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (701 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (16) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (191 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1077600000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 13 / 500, 139 / 4000, 179 / 4000, 111 / 2000, 67 / 1000, 159 / 2000, 93 / 1000, 27 / 250, 499 / 4000],
        ds := [3599 / 100000000, 27997 / 25000000, 4837 / 3125000, 212603 / 100000000, 58963 / 20000000, 393087 / 100000000, 131029 / 25000000, 349411 / 50000000, 931763 / 100000000, 1242351 / 100000000, 414117 / 25000000],
        B' := 3136 / 5,
        cert := { m := 1254, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (191 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (42 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (217 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (16 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (57 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (79 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (21 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (267 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (657 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (363 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (511 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (177 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (471 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (493 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (191 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (149 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (99 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (126 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (549 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (491 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (76 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (107 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (297 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (79 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (103 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (92 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (143 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (403 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (279 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (409 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (92 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (329 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (509 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (359 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (102 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (137 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (307 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (549 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (851 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (637 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (107 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (48) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (429 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 676300000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 139 / 4000, 179 / 4000, 111 / 2000, 67 / 1000, 159 / 2000, 93 / 1000, 27 / 250, 499 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 1063 / 500000, 737 / 250000, 39307 / 10000000, 5241 / 1000000, 69881 / 10000000, 3727 / 400000, 62117 / 5000000, 82823 / 5000000],
        B' := 4881 / 8,
        cert := { m := 1220, r := 1 / 4, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (31 / 40) { m := 1254, r := 0, t := 1 } 628 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (141 / 100) { m := 1254, r := 0, t := 1 } 628 0 0 1),
        ((2, 13), .pdd (42 / 25) { m := 1254, r := 0, t := 1 } 628 0 0 1),
        ((2, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i2_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w33_16 chain_18_P_i2_r6 = true := by
  decide +kernel

def chain_18_P_i2_r7 : WIntervalChainRat := {
  r := 7,
  X := 804220488 / 145,
  Dcell := 1241081,
  W_lo := 29 / 16,
  W_hi := 33 / 16,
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
        Rs := [1 / 342, 7 / 1000, 7 / 400, 57 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 73 / 1000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 88557 / 50000000, 236153 / 100000000, 314871 / 100000000, 104957 / 25000000, 559771 / 100000000, 373181 / 50000000, 19903 / 2000000],
        B' := 65309 / 100,
        cert := { m := 1306, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (197 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (207 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (459 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (88 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (109 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (91 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (277 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (79 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (134 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (98 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (299 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (447 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (149 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (859 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (227 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (99 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (467 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (207 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (829 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (321 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (212 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 9486600000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 139 / 4000, 179 / 4000, 111 / 2000, 67 / 1000, 159 / 2000, 93 / 1000, 27 / 250],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 1063 / 500000, 15091 / 5000000, 40243 / 10000000, 26829 / 5000000, 8943 / 1250000, 95393 / 10000000, 127191 / 10000000],
        B' := 59957 / 100,
        cert := { m := 1199, r := 7 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (141 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (63 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (87 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (327 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (186 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (208 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (58 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (161 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (183 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (104 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (26) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (311 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (361 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (411 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (343 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (439 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (547 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (327 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (76) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (432 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (264 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (683 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (437 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (109) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (130) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (151) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (496 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (128) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (164) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (205) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (245) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (124) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (177) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (229) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (293) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (364) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (121) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (207) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (295) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (382) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (489) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i2_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w33_16 chain_18_P_i2_r7 = true := by
  decide +kernel

def chain_18_P_i2_r8 : WIntervalChainRat := {
  r := 8,
  X := 352035914400 / 2281,
  Dcell := 27163265,
  W_lo := 29 / 16,
  W_hi := 33 / 16,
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
        Rs := [1 / 342, 11 / 1000, 23 / 1000, 139 / 4000, 179 / 4000, 111 / 2000, 67 / 1000, 159 / 2000, 93 / 1000],
        ds := [3419 / 100000000, 1799 / 4000000, 163183 / 100000000, 234387 / 100000000, 78129 / 25000000, 26043 / 6250000, 111117 / 20000000, 740781 / 100000000, 987709 / 100000000],
        B' := 12261 / 20,
        cert := { m := 1226, r := 1 / 10, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (929 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (163 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 9), .pdd (911 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (141 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (201 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (68 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (88 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (221 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (119 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (63 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (451 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (61 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (79 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (251 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (43 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (663 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (949 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (64 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (101 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (63 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (214 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (66 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (189 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (191 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (473 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (47 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (161 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (124 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (999 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (17 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (843 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (167 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (287 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i2_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w33_16 chain_18_P_i2_r8 = true := by
  decide +kernel

def chain_18_P_i2_r9 : WIntervalChainRat := {
  r := 9,
  X := 9974350821600 / 2977,
  Dcell := 461775501,
  W_lo := 29 / 16,
  W_hi := 33 / 16,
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
        Rs := [7 / 2000, 17 / 1000, 13 / 500, 139 / 4000, 179 / 4000, 111 / 2000, 67 / 1000, 159 / 2000],
        ds := [4899 / 100000000, 3459 / 3125000, 4837 / 3125000, 212603 / 100000000, 315493 / 100000000, 210329 / 50000000, 280439 / 50000000, 373919 / 50000000],
        B' := 29443 / 50,
        cert := { m := 1177, r := 18 / 25, t := 6 }
      },
      closures := [
        ((1, 17), .pdd (481 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (28 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (39 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (179 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (251 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (7 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (231 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (583 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (178 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (187 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (563 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (393 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (103 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (131 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (233 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (787 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (119 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (33 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (109 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (55 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (93 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (929 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (157 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (118 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (329 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (217 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (437 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (147 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (222 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (619 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i2_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w33_16 chain_18_P_i2_r9 = true := by
  decide +kernel

def chain_18_P_i2_r10 : WIntervalChainRat := {
  r := 10,
  X := 711533902046400 / 1949,
  Dcell := 16470692177,
  W_lo := 29 / 16,
  W_hi := 33 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000],
    B' := 27309 / 40,
    cert := { m := 1365, r := 9 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 51484000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 7 / 400, 13 / 500, 139 / 4000, 179 / 4000, 111 / 2000, 67 / 1000],
        ds := [2249 / 10000000, 9999 / 10000000, 3697 / 2500000, 1063 / 500000, 7949 / 2500000, 2131 / 500000, 56827 / 10000000],
        B' := 22973 / 40,
        cert := { m := 1148, r := 13 / 20, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (961 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (59 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (7 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (58 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (261 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (463 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (537 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (123 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (196 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (69 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (88 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (43 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (128 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (147 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (43 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (29) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (37) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (453 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (269 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (89 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (147 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (429 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (289 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (737 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (903 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i2_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w33_16 chain_18_P_i2_r10 = true := by
  decide +kernel

def chain_18_P_i2_r11 : WIntervalChainRat := {
  r := 11,
  X := 2220818880734618400 / 1919,
  Dcell := 34271896307633,
  W_lo := 29 / 16,
  W_hi := 33 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000],
    B' := 3481 / 5,
    cert := { m := 1392, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 151050000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 7 / 400, 13 / 500, 139 / 4000, 179 / 4000, 111 / 2000],
        ds := [1209 / 10000000, 5519 / 5000000, 3697 / 2500000, 1063 / 500000, 7949 / 2500000, 43103 / 10000000],
        B' := 30247 / 50,
        cert := { m := 1209, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (479 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (131 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (31 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (103 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (283 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (477 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (417 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (138 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (349 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (851 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (101 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (33 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (467 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (62 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (191 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (893 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (197 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (261 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (329 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (201 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i2_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w33_16 chain_18_P_i2_r11 = true := by
  decide +kernel

def caps_18_w37_16_pairs : List (ℕ × ℕ) :=
  [(7, 800), (7, 400), (13, 500), (69, 2000), (89, 2000), (11, 200), (133, 2000), (63, 800), (369, 4000), (107, 1000), (99, 800), (57, 400), (659, 4000), (153, 800), (9, 40), (271, 1000), (0, 1)]
def caps_18_w37_16 : List ℚ := ratCapsToList caps_18_w37_16_pairs
theorem caps_18_w37_16_ok : checkRatCapsNatDyadic 18 2048 37 16 caps_18_w37_16_pairs = true := by
  decide +kernel

def chain_18_P_i3_r4 : WIntervalChainRat := {
  r := 4,
  X := 8197200 / 21077,
  Dcell := 253,
  W_lo := 33 / 16,
  W_hi := 37 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133, 13 / 114],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000, 389029 / 20000000],
    B' := 38619 / 50,
    cert := { m := 1544, r := 19 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 15733000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 21 / 2000, 21 / 1000, 29 / 1000, 41 / 1000, 51 / 1000, 23 / 400, 127 / 2000, 161 / 2000, 161 / 2000, 23 / 250, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 28761 / 100000000, 90411 / 100000000, 30137 / 25000000, 160731 / 100000000, 53577 / 25000000, 57149 / 20000000, 190497 / 50000000, 507993 / 100000000, 27093 / 4000000, 9031 / 1000000, 907909 / 50000000],
        B' := 149397 / 200,
        cert := { m := 1493, r := 97 / 100, t := 6 }
      },
      closures := [
        ((3, 14), .pdd (39 / 40) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (229 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (11 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (157 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (949 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (49 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (351 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (283 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (893 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (117 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (837 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (107 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (271 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (871 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (3) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (761 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (263 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (181 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (817 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (23 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 936370000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 200, 27 / 1000, 73 / 2000, 101 / 2000, 121 / 2000, 127 / 2000, 161 / 2000, 83 / 1000, 13 / 125, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 2333 / 3125000, 20333 / 20000000, 67777 / 50000000, 180739 / 100000000, 120493 / 50000000, 64263 / 20000000, 21421 / 5000000, 571227 / 100000000, 761637 / 100000000, 253879 / 25000000, 677011 / 50000000],
        B' := 36577 / 50,
        cert := { m := 1463, r := 2 / 25, t := 2 }
      },
      closures := [
        ((3, 13), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (493 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (37 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (919 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (149 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (309 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (104 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (113 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (67 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (199 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (111 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (877 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (281 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (209 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (241 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (521 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (951 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (129 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (779 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (823 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (104 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (431 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 168300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 7 / 1000, 7 / 400, 63 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 63 / 800, 83 / 1000, 13 / 125, 13 / 125, 59 / 500, 279 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 73691 / 50000000, 19651 / 10000000, 131007 / 50000000, 349353 / 100000000, 93161 / 20000000, 310537 / 50000000, 828099 / 100000000, 276033 / 25000000, 92011 / 6250000, 1107139 / 50000000],
        B' := 138279 / 200,
        cert := { m := 1382, r := 79 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (117 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (917 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (13 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (209 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (74 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (99 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (257 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (319 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (169 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (331 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (561 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (857 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (29 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (57 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (28 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (949 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (29 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (177 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (118 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (11 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (77 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (236 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (77 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (979 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (637 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1944800000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 125, 13 / 500, 69 / 2000, 89 / 2000, 11 / 200, 133 / 2000, 63 / 800, 369 / 4000, 107 / 1000, 99 / 800, 57 / 400, 659 / 4000],
        ds := [3419 / 100000000, 9897 / 10000000, 158067 / 100000000, 210757 / 100000000, 28101 / 10000000, 9367 / 2500000, 249787 / 50000000, 666099 / 100000000, 222033 / 25000000, 74011 / 6250000, 789451 / 50000000, 2105203 / 100000000, 1403469 / 50000000],
        B' := 16003 / 25,
        cert := { m := 1280, r := 6 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (59 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (57 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (63 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (493 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (293 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (81 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (141 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (737 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (919 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (111 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (563 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (43 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (157 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (39 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (47 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (639 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (171 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (239 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (156 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (389 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (197 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (43 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (189 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (289 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (161 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (257 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (83 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (181 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (318 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (971 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (401 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (129 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (113 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (496 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 3), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (117 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (377 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (165 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 3), .pdd (7 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (248 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 6528300000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 89 / 2000, 11 / 200, 133 / 2000, 63 / 800, 369 / 4000, 107 / 1000, 99 / 800, 57 / 400, 659 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20567 / 10000000, 14043 / 5000000, 37449 / 10000000, 49933 / 10000000, 33289 / 5000000, 88771 / 10000000, 59181 / 5000000, 19727 / 1250000, 105211 / 5000000, 280563 / 10000000],
        B' := 15548 / 25,
        cert := { m := 1243, r := 21 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (121 / 100) { m := 1280, r := 0, t := 1 } 641 0 0 1),
        ((1, 16), .pdd (33 / 25) { m := 1280, r := 0, t := 1 } 641 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (13 / 5) { m := 1280, r := 0, t := 1 } 641 0 0 1),
        ((2, 13), .pdd (281 / 100) { m := 1280, r := 0, t := 1 } 641 0 0 1),
        ((2, 14), .pdd (313 / 100) { m := 1280, r := 0, t := 1 } 641 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i3_r4_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w37_16 chain_18_P_i3_r4 = true := by
  decide +kernel

def chain_18_P_i3_r5 : WIntervalChainRat := {
  r := 5,
  X := 37108800 / 3689,
  Dcell := 4295,
  W_lo := 33 / 16,
  W_hi := 37 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 153239 / 200,
    cert := { m := 1532, r := 39 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 5195100000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 13 / 400, 41 / 1000, 51 / 1000, 127 / 2000, 8 / 125, 161 / 2000, 161 / 2000, 51 / 500],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 1569343 / 100000000],
        B' := 145467 / 200,
        cert := { m := 1454, r := 67 / 100, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (991 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (57 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (83 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (231 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (147 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (229 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (333 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (53 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (519 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (109 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (689 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (921 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (787 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (867 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (71 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (173 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (5 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (409 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (997 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (377 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (427 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 69237000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 41 / 2000, 33 / 1000, 43 / 1000, 11 / 200, 8 / 125, 63 / 800, 183 / 2000, 13 / 125, 13 / 125, 129 / 1000],
        ds := [3419 / 100000000, 28977 / 100000000, 58091 / 50000000, 15491 / 10000000, 206547 / 100000000, 275397 / 100000000, 367197 / 100000000, 489597 / 100000000, 652797 / 100000000, 870397 / 100000000, 116053 / 10000000, 2329767 / 100000000],
        B' := 16808 / 25,
        cert := { m := 1344, r := 16 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (29 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (943 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (81 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (199 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (39 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (13 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (223 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (311 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (87 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (581 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (933 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (179 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (74 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (89 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (311 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (87 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (431 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (162 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (973 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (149 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (88 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (673 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (84 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (643 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (102 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (123 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (58 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (223 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (102 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (321 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (153 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (231 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 153330000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 7 / 400, 13 / 500, 69 / 2000, 89 / 2000, 11 / 200, 133 / 2000, 63 / 800, 369 / 4000, 107 / 1000, 99 / 800, 57 / 400],
        ds := [1439 / 10000000, 1351 / 1250000, 3697 / 2500000, 20567 / 10000000, 28351 / 10000000, 18901 / 5000000, 50403 / 10000000, 13441 / 2000000, 89607 / 10000000, 119477 / 10000000, 159303 / 10000000, 42481 / 2000000],
        B' := 62369 / 100,
        cert := { m := 1247, r := 19 / 50, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (969 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (54 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (151 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (183 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (108 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (529 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (641 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (188 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (91 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (933 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (59 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (72 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (169 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (102 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((7, 6), .pdd (97 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (291 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (197 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (501 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (304 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (713 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (187 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (131 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (98) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (133) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (169) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (273 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (629 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (110) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (165) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (224) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (85 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (491 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (172) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (257) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 3), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (62) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (143) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (251) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 690440000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 89 / 2000, 11 / 200, 133 / 2000, 63 / 800, 369 / 4000, 107 / 1000, 99 / 800, 57 / 400],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20567 / 10000000, 28351 / 10000000, 18901 / 5000000, 50403 / 10000000, 13441 / 2000000, 89607 / 10000000, 119477 / 10000000, 159303 / 10000000, 42481 / 2000000],
        B' := 15459 / 25,
        cert := { m := 1236, r := 18 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (609 / 1000) { m := 1247, r := 0, t := 1 } 624 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i3_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w37_16 chain_18_P_i3_r5 = true := by
  decide +kernel

def chain_18_P_i3_r6 : WIntervalChainRat := {
  r := 6,
  X := 946144800 / 3671,
  Dcell := 73005,
  W_lo := 33 / 16,
  W_hi := 37 / 16,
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
        Rs := [1 / 342, 2 / 323, 29 / 2000, 1 / 40, 33 / 1000, 17 / 400, 51 / 1000, 127 / 2000, 157 / 2000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 68757 / 100000000, 128769 / 100000000, 171693 / 100000000, 57231 / 25000000, 19077 / 6250000, 6359 / 1562500, 108527 / 20000000, 361757 / 50000000, 489951 / 50000000],
        B' := 17339 / 25,
        cert := { m := 1387, r := 3 / 25, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (187 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (467 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (337 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (119 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (899 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (301 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (487 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (73 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (199 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (379 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (167 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (343 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (107 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (64 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (146 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (111 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (701 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (16) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (191 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1077600000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 13 / 500, 69 / 2000, 89 / 2000, 11 / 200, 133 / 2000, 63 / 800, 369 / 4000, 107 / 1000, 99 / 800],
        ds := [3599 / 100000000, 27997 / 25000000, 38621 / 25000000, 205979 / 100000000, 290067 / 100000000, 96689 / 25000000, 20627 / 4000000, 687567 / 100000000, 229189 / 25000000, 611171 / 50000000, 162979 / 10000000],
        B' := 25141 / 40,
        cert := { m := 1257, r := 1 / 20, t := 2 }
      },
      closures := [
        ((1, 17), .pdd (191 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (42 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (217 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (16 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (23 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (319 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (106 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (27 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (166 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (183 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (129 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (143 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (951 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (251 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (779 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (11) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (76 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (101 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (257 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (559 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (31 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (109 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (151 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (201 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (53 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (189 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (147 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (207 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (573 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (839 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (189 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (337 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (523 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (368 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (421 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (141 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (317 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (567 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (879 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (657 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (22) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (99 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (177 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 783590000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 89 / 2000, 11 / 200, 133 / 2000, 63 / 800, 369 / 4000, 107 / 1000, 99 / 800],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20567 / 10000000, 14503 / 5000000, 1547 / 400000, 51567 / 10000000, 17189 / 2500000, 3667 / 400000, 61117 / 5000000, 162979 / 10000000],
        B' := 122289 / 200,
        cert := { m := 1222, r := 89 / 100, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (103 / 125) { m := 1257, r := 0, t := 1 } 629 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (153 / 100) { m := 1257, r := 0, t := 1 } 629 0 0 1),
        ((2, 13), .pdd (9 / 5) { m := 1257, r := 0, t := 1 } 629 0 0 1),
        ((2, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i3_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w37_16 chain_18_P_i3_r6 = true := by
  decide +kernel

def chain_18_P_i3_r7 : WIntervalChainRat := {
  r := 7,
  X := 804220488 / 145,
  Dcell := 1241081,
  W_lo := 33 / 16,
  W_hi := 37 / 16,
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
        Rs := [1 / 342, 7 / 1000, 7 / 400, 57 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 73 / 1000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 88557 / 50000000, 236153 / 100000000, 314871 / 100000000, 104957 / 25000000, 559771 / 100000000, 373181 / 50000000, 19903 / 2000000],
        B' := 65309 / 100,
        cert := { m := 1306, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (197 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (207 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (459 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (88 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (109 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (91 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (277 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (79 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (134 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (98 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (299 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (447 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (149 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (859 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (227 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (99 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (467 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (207 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (829 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (321 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (212 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 9486600000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 89 / 2000, 11 / 200, 133 / 2000, 63 / 800, 369 / 4000, 107 / 1000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20567 / 10000000, 29611 / 10000000, 19741 / 5000000, 52643 / 10000000, 70191 / 10000000, 93589 / 10000000, 62393 / 5000000],
        B' := 6009 / 10,
        cert := { m := 1201, r := 4 / 5, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (141 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (63 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (87 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (327 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (186 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (208 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (117 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (14) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (163 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (21) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (131 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (157 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (73 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (83 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (349 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (447 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (557 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (667 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (155 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (881 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (269 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (348 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (89) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (111) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (133) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (154) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (102) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (132) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (169) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (210) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (251) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (127) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (181) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (235) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (300) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (374) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (213) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (305) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (395) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (505) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i3_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w37_16 chain_18_P_i3_r7 = true := by
  decide +kernel

def chain_18_P_i3_r8 : WIntervalChainRat := {
  r := 8,
  X := 352035914400 / 2281,
  Dcell := 27163265,
  W_lo := 33 / 16,
  W_hi := 37 / 16,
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
        Rs := [1 / 342, 11 / 1000, 23 / 1000, 69 / 2000, 89 / 2000, 11 / 200, 133 / 2000, 63 / 800, 369 / 4000],
        ds := [3419 / 100000000, 1799 / 4000000, 163183 / 100000000, 28797 / 12500000, 307169 / 100000000, 409559 / 100000000, 546079 / 100000000, 364053 / 50000000, 970809 / 100000000],
        B' := 122797 / 200,
        cert := { m := 1227, r := 97 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (929 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (163 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 9), .pdd (23 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (71 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (89 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (223 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (6 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (103 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (159 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (91 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (154 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (399 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (129 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (64 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (219 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (169 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (242 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (131 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (257 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (509 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (218 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (27 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (193 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (49 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (243 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (193 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (33 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (51 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (51 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (349 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (173 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (86 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (147 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i3_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w37_16 chain_18_P_i3_r8 = true := by
  decide +kernel

def chain_18_P_i3_r9 : WIntervalChainRat := {
  r := 9,
  X := 9974350821600 / 2977,
  Dcell := 461775501,
  W_lo := 33 / 16,
  W_hi := 37 / 16,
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
        Rs := [7 / 2000, 17 / 1000, 13 / 500, 69 / 2000, 89 / 2000, 11 / 200, 133 / 2000, 63 / 800],
        ds := [4899 / 100000000, 3459 / 3125000, 38621 / 25000000, 205979 / 100000000, 309237 / 100000000, 412317 / 100000000, 549757 / 100000000, 73301 / 10000000],
        B' := 117977 / 200,
        cert := { m := 1179, r := 77 / 100, t := 6 }
      },
      closures := [
        ((1, 17), .pdd (481 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (28 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (39 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (179 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (127 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (177 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (233 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (147 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (719 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (377 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (569 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (793 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (52 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (66 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (19 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (401 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (169 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (111 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (28) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (237 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (473 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (16) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (241 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (168 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (221 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (449 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (179 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (151 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (228 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (318 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i3_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w37_16 chain_18_P_i3_r9 = true := by
  decide +kernel

def chain_18_P_i3_r10 : WIntervalChainRat := {
  r := 10,
  X := 2134601706139200 / 6739,
  Dcell := 16470692177,
  W_lo := 33 / 16,
  W_hi := 37 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000],
    B' := 136289 / 200,
    cert := { m := 1362, r := 89 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 51484000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 7 / 400, 13 / 500, 69 / 2000, 89 / 2000, 11 / 200, 133 / 2000],
        ds := [2249 / 10000000, 9999 / 10000000, 3697 / 2500000, 20567 / 10000000, 31443 / 10000000, 10481 / 2500000, 55899 / 10000000],
        B' := 28687 / 50,
        cert := { m := 1147, r := 12 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (961 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (59 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (7 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (58 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (261 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (463 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (537 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (311 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (198 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (97 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (103 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (89 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (217 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (129 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (15) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (219 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (148 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (377 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (231 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (274 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (181 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (299 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (437 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (589 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (751 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (919 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i3_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w37_16 chain_18_P_i3_r10 = true := by
  decide +kernel

def chain_18_P_i3_r11 : WIntervalChainRat := {
  r := 11,
  X := 4441637761469236800 / 4423,
  Dcell := 34271896307633,
  W_lo := 33 / 16,
  W_hi := 37 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000],
    B' := 27797 / 40,
    cert := { m := 1389, r := 17 / 20, t := 6 }
  },
  steps := [
    {
      lamPrev := 151050000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 7 / 400, 13 / 500, 69 / 2000, 89 / 2000, 11 / 200],
        ds := [1209 / 10000000, 5519 / 5000000, 3697 / 2500000, 20567 / 10000000, 31449 / 10000000, 10483 / 2500000],
        B' := 120861 / 200,
        cert := { m := 1208, r := 61 / 100, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (479 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (131 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (31 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (103 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (283 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (477 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (421 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (279 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (333 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (943 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (25 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (79 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (193 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (91 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (133 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (168 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (409 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i3_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w37_16 chain_18_P_i3_r11 = true := by
  decide +kernel

def caps_18_w39_16_pairs : List (ℕ × ℕ) :=
  [(7, 800), (7, 400), (13, 500), (69, 2000), (177, 4000), (219, 4000), (33, 500), (157, 2000), (367, 4000), (213, 2000), (123, 1000), (71, 500), (41, 250), (381, 2000), (28, 125), (27, 100), (0, 1)]
def caps_18_w39_16 : List ℚ := ratCapsToList caps_18_w39_16_pairs
theorem caps_18_w39_16_ok : checkRatCapsNatDyadic 18 2048 39 16 caps_18_w39_16_pairs = true := by
  decide +kernel

def chain_18_P_i4_r4 : WIntervalChainRat := {
  r := 4,
  X := 455400 / 1337,
  Dcell := 253,
  W_lo := 37 / 16,
  W_hi := 39 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133, 13 / 114],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000, 389029 / 20000000],
    B' := 154237 / 200,
    cert := { m := 1542, r := 37 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 15733000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 21 / 2000, 21 / 1000, 29 / 1000, 41 / 1000, 51 / 1000, 23 / 400, 127 / 2000, 161 / 2000, 161 / 2000, 23 / 250, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 28761 / 100000000, 90411 / 100000000, 30137 / 25000000, 160731 / 100000000, 53577 / 25000000, 57149 / 20000000, 190497 / 50000000, 507993 / 100000000, 27093 / 4000000, 9031 / 1000000, 907909 / 50000000],
        B' := 74579 / 100,
        cert := { m := 1491, r := 29 / 50, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (39 / 40) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (229 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (11 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (157 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (949 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (49 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (351 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (283 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (893 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (117 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (837 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (107 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (271 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (871 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (3) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (761 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (263 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (181 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (817 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (23 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 936370000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 200, 27 / 1000, 73 / 2000, 101 / 2000, 121 / 2000, 127 / 2000, 161 / 2000, 83 / 1000, 13 / 125, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 2333 / 3125000, 20333 / 20000000, 67777 / 50000000, 180739 / 100000000, 120493 / 50000000, 64263 / 20000000, 21421 / 5000000, 571227 / 100000000, 761637 / 100000000, 253879 / 25000000, 677011 / 50000000],
        B' := 146069 / 200,
        cert := { m := 1460, r := 69 / 100, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (493 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (37 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (919 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (149 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (309 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (104 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (113 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (67 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (199 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (111 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (877 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (281 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (209 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (241 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (521 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (951 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (129 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (779 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (823 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (104 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (431 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 168300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 7 / 1000, 7 / 400, 63 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 157 / 2000, 83 / 1000, 13 / 125, 13 / 125, 59 / 500, 279 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 73691 / 50000000, 19651 / 10000000, 131007 / 50000000, 349353 / 100000000, 93161 / 20000000, 310537 / 50000000, 828099 / 100000000, 276033 / 25000000, 92011 / 6250000, 1107139 / 50000000],
        B' := 3451 / 5,
        cert := { m := 1380, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (117 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (917 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (13 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (209 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (74 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (99 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (257 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (319 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (169 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (331 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (561 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (857 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (117 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (72 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (113 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (479 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (73 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (177 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (118 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (11 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (77 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (236 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (77 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (979 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (637 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1944800000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 125, 13 / 500, 69 / 2000, 177 / 4000, 219 / 4000, 33 / 500, 157 / 2000, 367 / 4000, 213 / 2000, 123 / 1000, 71 / 500, 41 / 250],
        ds := [3419 / 100000000, 9897 / 10000000, 78309 / 50000000, 26103 / 12500000, 278433 / 100000000, 92811 / 25000000, 30937 / 6250000, 65999 / 10000000, 879987 / 100000000, 293329 / 25000000, 782211 / 50000000, 2085897 / 100000000, 2781197 / 100000000],
        B' := 15996 / 25,
        cert := { m := 1279, r := 17 / 25, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (59 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (57 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (63 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (493 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (293 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (409 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (57 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (149 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (232 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (569 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (869 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (79 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (197 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (237 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (651 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (87 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (243 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (159 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (198 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (219 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (192 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (294 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (819 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (523 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (84 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (184 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (323 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (494 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (821 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (53 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (579 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (102) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 3), .pdd (27 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (119 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (383 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (837 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 3), .pdd (179 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (157 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (507 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 7224600000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 177 / 4000, 219 / 4000, 33 / 500, 157 / 2000, 367 / 4000, 213 / 2000, 123 / 1000, 71 / 500, 41 / 250],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20567 / 10000000, 27819 / 10000000, 37093 / 10000000, 24729 / 5000000, 13189 / 2000000, 87927 / 10000000, 117237 / 10000000, 39079 / 2500000, 104211 / 5000000, 277897 / 10000000],
        B' := 1243 / 2,
        cert := { m := 1243, r := 0, t := 1 }
      },
      closures := [
        ((1, 15), .pdd (29 / 25) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((1, 16), .pdd (127 / 100) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (247 / 100) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 13), .pdd (67 / 25) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 14), .pdd (3) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i4_r4_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w39_16 chain_18_P_i4_r4 = true := by
  decide +kernel

def chain_18_P_i4_r5 : WIntervalChainRat := {
  r := 5,
  X := 30924000 / 3493,
  Dcell := 4295,
  W_lo := 37 / 16,
  W_hi := 39 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 153009 / 200,
    cert := { m := 1530, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 5195100000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 13 / 400, 41 / 1000, 51 / 1000, 127 / 2000, 8 / 125, 161 / 2000, 161 / 2000, 51 / 500],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 1569343 / 100000000],
        B' := 145237 / 200,
        cert := { m := 1452, r := 37 / 100, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (991 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (57 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (83 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (231 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (147 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (229 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (333 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (53 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (519 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (109 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (689 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (921 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (787 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (867 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (71 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (173 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (5 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (409 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (997 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (377 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (427 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 69237000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 41 / 2000, 33 / 1000, 43 / 1000, 219 / 4000, 8 / 125, 157 / 2000, 183 / 2000, 13 / 125, 13 / 125, 129 / 1000],
        ds := [3419 / 100000000, 28977 / 100000000, 58091 / 50000000, 15491 / 10000000, 206547 / 100000000, 275397 / 100000000, 367197 / 100000000, 489597 / 100000000, 652797 / 100000000, 870397 / 100000000, 116053 / 10000000, 2329767 / 100000000],
        B' := 67117 / 100,
        cert := { m := 1342, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (29 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (943 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (81 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (199 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (39 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (13 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (223 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (311 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (87 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (581 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (471 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (9 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (299 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (449 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (157 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (879 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (431 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (162 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (973 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (3 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (71 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (679 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (113 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (169 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (643 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (102 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (123 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (58 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (223 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (102 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (321 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (153 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (231 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 153330000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 7 / 400, 13 / 500, 69 / 2000, 177 / 4000, 219 / 4000, 33 / 500, 157 / 2000, 367 / 4000, 213 / 2000, 123 / 1000, 71 / 500],
        ds := [1439 / 10000000, 1351 / 1250000, 3697 / 2500000, 20567 / 10000000, 1407 / 500000, 37521 / 10000000, 12507 / 2500000, 13341 / 2000000, 88941 / 10000000, 29647 / 2500000, 79059 / 5000000, 26353 / 1250000],
        B' := 15577 / 25,
        cert := { m := 1246, r := 4 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (969 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (54 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (151 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (183 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (108 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (529 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (641 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (188 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (91 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (471 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (29 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (17) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (103 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((7, 6), .pdd (99 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (148 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (201 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (51) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (619 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (363 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (381 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (333 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (997 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (135) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (172) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (277 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (64) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (112) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (168) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (227) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (87 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (176) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (263) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 3), .pdd (25 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (63) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (145) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (254) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 732940000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 177 / 4000, 219 / 4000, 33 / 500, 157 / 2000, 367 / 4000, 213 / 2000, 123 / 1000, 71 / 500],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20567 / 10000000, 1407 / 500000, 37521 / 10000000, 12507 / 2500000, 13341 / 2000000, 88941 / 10000000, 29647 / 2500000, 79059 / 5000000, 26353 / 1250000],
        B' := 2471 / 4,
        cert := { m := 1235, r := 1 / 2, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (577 / 1000) { m := 1246, r := 0, t := 1 } 624 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i4_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w39_16 chain_18_P_i4_r5 = true := by
  decide +kernel

def chain_18_P_i4_r6 : WIntervalChainRat := {
  r := 6,
  X := 4730724000 / 20633,
  Dcell := 73005,
  W_lo := 37 / 16,
  W_hi := 39 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000],
    B' := 75423 / 100,
    cert := { m := 1508, r := 23 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 1025500000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 29 / 2000, 1 / 40, 33 / 1000, 17 / 400, 51 / 1000, 127 / 2000, 157 / 2000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 68757 / 100000000, 128769 / 100000000, 171693 / 100000000, 57231 / 25000000, 19077 / 6250000, 6359 / 1562500, 108527 / 20000000, 361757 / 50000000, 489951 / 50000000],
        B' := 69251 / 100,
        cert := { m := 1385, r := 1 / 50, t := 2 }
      },
      closures := [
        ((3, 13), .pdd (187 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (467 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (337 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (119 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (899 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (301 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (487 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (73 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (199 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (379 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (167 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (343 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (107 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (64 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (146 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (111 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (701 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (16) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (191 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1077600000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 13 / 500, 69 / 2000, 177 / 4000, 219 / 4000, 33 / 500, 157 / 2000, 367 / 4000, 213 / 2000, 123 / 1000],
        ds := [3599 / 100000000, 27997 / 25000000, 38621 / 25000000, 205979 / 100000000, 143133 / 50000000, 47711 / 12500000, 254459 / 50000000, 339279 / 50000000, 113093 / 12500000, 603163 / 50000000, 321687 / 20000000],
        B' := 125661 / 200,
        cert := { m := 1256, r := 61 / 100, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (191 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (42 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (217 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (16 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (23 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (319 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (106 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (27 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (166 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (37 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (261 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (361 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (61 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (507 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (393 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (111 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (153 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (102 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (259 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (57 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (79 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (111 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (154 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (41) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (191 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (148 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (417 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (289 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (427 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (96 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (343 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (266 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (749 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (107 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (72 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (161 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (288 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (447 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (673 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (45 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (507 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (453 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 859390000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 177 / 4000, 219 / 4000, 33 / 500, 157 / 2000, 367 / 4000, 213 / 2000, 123 / 1000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20567 / 10000000, 14313 / 5000000, 4771 / 1250000, 50891 / 10000000, 13571 / 2000000, 45237 / 5000000, 15079 / 1250000, 160843 / 10000000],
        B' := 24449 / 40,
        cert := { m := 1222, r := 9 / 20, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (199 / 250) { m := 1256, r := 0, t := 1 } 629 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (73 / 50) { m := 1256, r := 0, t := 1 } 629 0 0 1),
        ((2, 13), .pdd (173 / 100) { m := 1256, r := 0, t := 1 } 629 0 0 1),
        ((2, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i4_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w39_16 chain_18_P_i4_r6 = true := by
  decide +kernel

def chain_18_P_i4_r7 : WIntervalChainRat := {
  r := 7,
  X := 804220488 / 145,
  Dcell := 1241081,
  W_lo := 37 / 16,
  W_hi := 39 / 16,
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
        Rs := [1 / 342, 7 / 1000, 7 / 400, 57 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 73 / 1000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 88557 / 50000000, 236153 / 100000000, 314871 / 100000000, 104957 / 25000000, 559771 / 100000000, 373181 / 50000000, 19903 / 2000000],
        B' := 65309 / 100,
        cert := { m := 1306, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (197 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (207 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (459 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (88 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (109 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (91 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (277 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (79 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (134 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (98 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (299 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (447 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (149 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (859 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (227 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (99 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (467 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (207 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (829 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (321 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (212 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 9486600000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 177 / 4000, 219 / 4000, 33 / 500, 157 / 2000, 367 / 4000, 213 / 2000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20567 / 10000000, 3663 / 1250000, 1221 / 312500, 407 / 78125, 34731 / 5000000, 11577 / 1250000, 3859 / 312500],
        B' := 120293 / 200,
        cert := { m := 1202, r := 93 / 100, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (141 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (63 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (87 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (327 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (186 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (208 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (117 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (14) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (163 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (213 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (53 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (317 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (184 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (419 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (353 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (451 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (281 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (673 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (391 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (889 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (274 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (709 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (907 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (113) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (135) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (157) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (103) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (133) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (170) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (212) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (254) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (129) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (184) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (239) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (305) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (380) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (128) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (217) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (310) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (401) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (513) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i4_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w39_16 chain_18_P_i4_r7 = true := by
  decide +kernel

def chain_18_P_i4_r8 : WIntervalChainRat := {
  r := 8,
  X := 352035914400 / 2281,
  Dcell := 27163265,
  W_lo := 37 / 16,
  W_hi := 39 / 16,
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
        Rs := [1 / 342, 11 / 1000, 23 / 1000, 69 / 2000, 177 / 4000, 219 / 4000, 33 / 500, 157 / 2000, 367 / 4000],
        ds := [3419 / 100000000, 1799 / 4000000, 163183 / 100000000, 227721 / 100000000, 75907 / 25000000, 202419 / 50000000, 67473 / 12500000, 719713 / 100000000, 479809 / 50000000],
        B' := 61461 / 100,
        cert := { m := 1229, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (929 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (163 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 9), .pdd (23 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (71 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (89 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (223 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (61 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (52 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (321 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (23 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (311 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (403 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (13 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (129 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (221 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (683 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (977 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (66 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (21 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (261 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (519 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (222 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (137 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (98 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (49 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (487 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (167 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (257 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (26 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (71 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (44 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (299 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i4_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w39_16 chain_18_P_i4_r8 = true := by
  decide +kernel

def chain_18_P_i4_r9 : WIntervalChainRat := {
  r := 9,
  X := 9974350821600 / 2977,
  Dcell := 461775501,
  W_lo := 37 / 16,
  W_hi := 39 / 16,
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
        Rs := [7 / 2000, 17 / 1000, 13 / 500, 69 / 2000, 177 / 4000, 219 / 4000, 33 / 500, 157 / 2000],
        ds := [4899 / 100000000, 3459 / 3125000, 38621 / 25000000, 205979 / 100000000, 76703 / 25000000, 409083 / 100000000, 136361 / 25000000, 727259 / 100000000],
        B' := 59017 / 100,
        cert := { m := 1180, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (481 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (28 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (39 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (179 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (127 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (177 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (233 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (147 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (719 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (381 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (23 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (801 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (53 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (133 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (24 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (809 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (61 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (17) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (112 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (283 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (483 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (241 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (163 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (49 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (171 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (45) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (453 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (181 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (61 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (46) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (641 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i4_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w39_16 chain_18_P_i4_r9 = true := by
  decide +kernel

def chain_18_P_i4_r10 : WIntervalChainRat := {
  r := 10,
  X := 1067300853069600 / 3829,
  Dcell := 16470692177,
  W_lo := 37 / 16,
  W_hi := 39 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000],
    B' := 136059 / 200,
    cert := { m := 1360, r := 59 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 51484000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 7 / 400, 13 / 500, 69 / 2000, 177 / 4000, 219 / 4000, 33 / 500],
        ds := [2249 / 10000000, 9999 / 10000000, 3697 / 2500000, 20567 / 10000000, 30709 / 10000000, 41103 / 10000000, 13701 / 2500000],
        B' := 14329 / 25,
        cert := { m := 1146, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (961 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (59 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (7 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (58 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (261 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (463 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (537 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (311 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (198 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (97 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (52 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (141 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (179 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (22) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (261 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (76 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (111 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (299 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (381 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (233 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (277 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (61 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (89 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (60) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (153 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (468 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i4_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w39_16 chain_18_P_i4_r10 = true := by
  decide +kernel

def chain_18_P_i4_r11 : WIntervalChainRat := {
  r := 11,
  X := 2220818880734618400 / 2513,
  Dcell := 34271896307633,
  W_lo := 37 / 16,
  W_hi := 39 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000],
    B' := 27751 / 40,
    cert := { m := 1387, r := 11 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 151050000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 7 / 400, 13 / 500, 69 / 2000, 177 / 4000, 219 / 4000],
        ds := [1209 / 10000000, 5519 / 5000000, 3697 / 2500000, 20567 / 10000000, 30709 / 10000000, 1663 / 400000],
        B' := 12069 / 20,
        cert := { m := 1206, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (479 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (131 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (31 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (103 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (283 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (477 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (421 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (279 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (673 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (238 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (63 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (16) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (39 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (459 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (143 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (101 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (134 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (339 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (413 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i4_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w39_16 chain_18_P_i4_r11 = true := by
  decide +kernel

def caps_18_w21_8_pairs : List (ℕ × ℕ) :=
  [(7, 800), (7, 400), (13, 500), (69, 2000), (11, 250), (109, 2000), (263, 4000), (39, 500), (73, 800), (53, 500), (489, 4000), (141, 1000), (163, 1000), (757, 4000), (891, 4000), (537, 2000), (0, 1)]
def caps_18_w21_8 : List ℚ := ratCapsToList caps_18_w21_8_pairs
theorem caps_18_w21_8_ok : checkRatCapsNatDyadic 18 2048 21 8 caps_18_w21_8_pairs = true := by
  decide +kernel

def chain_18_P_i5_r4 : WIntervalChainRat := {
  r := 4,
  X := 6557760 / 21733,
  Dcell := 253,
  W_lo := 39 / 16,
  W_hi := 21 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133, 13 / 114],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000, 389029 / 20000000],
    B' := 154019 / 200,
    cert := { m := 1540, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 15733000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 21 / 2000, 21 / 1000, 29 / 1000, 41 / 1000, 51 / 1000, 23 / 400, 127 / 2000, 161 / 2000, 161 / 2000, 23 / 250, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 28761 / 100000000, 90411 / 100000000, 30137 / 25000000, 160731 / 100000000, 53577 / 25000000, 57149 / 20000000, 190497 / 50000000, 507993 / 100000000, 27093 / 4000000, 9031 / 1000000, 907909 / 50000000],
        B' := 7447 / 10,
        cert := { m := 1489, r := 2 / 5, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (39 / 40) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (229 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (11 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (157 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (949 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (49 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (351 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (283 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (893 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (117 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (837 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (107 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (271 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (871 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (3) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (761 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (263 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (181 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (817 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (23 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 936370000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 200, 27 / 1000, 73 / 2000, 101 / 2000, 121 / 2000, 127 / 2000, 161 / 2000, 83 / 1000, 13 / 125, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 2333 / 3125000, 20333 / 20000000, 67777 / 50000000, 180739 / 100000000, 120493 / 50000000, 64263 / 20000000, 21421 / 5000000, 571227 / 100000000, 761637 / 100000000, 253879 / 25000000, 677011 / 50000000],
        B' := 145851 / 200,
        cert := { m := 1458, r := 51 / 100, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (493 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (37 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (919 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (149 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (309 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (104 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (113 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (67 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (199 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (111 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (877 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (281 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (209 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (241 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (521 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (951 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (129 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (779 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (823 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (104 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (431 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 168300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 7 / 1000, 7 / 400, 63 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 39 / 500, 83 / 1000, 13 / 125, 13 / 125, 59 / 500, 279 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 73691 / 50000000, 19651 / 10000000, 131007 / 50000000, 349353 / 100000000, 93161 / 20000000, 310537 / 50000000, 828099 / 100000000, 276033 / 25000000, 92011 / 6250000, 1107139 / 50000000],
        B' := 68911 / 100,
        cert := { m := 1378, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (117 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (917 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (13 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (209 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (74 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (99 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (257 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (319 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (169 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (331 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (561 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (857 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (6 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (293 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (144 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (39 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (149 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (177 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (118 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (11 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (77 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (236 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (77 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (979 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (637 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1944800000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 125, 13 / 500, 69 / 2000, 11 / 250, 109 / 2000, 263 / 4000, 39 / 500, 73 / 800, 53 / 500, 489 / 4000, 141 / 1000, 163 / 1000],
        ds := [3419 / 100000000, 9897 / 10000000, 30939 / 20000000, 206261 / 100000000, 55003 / 20000000, 366687 / 100000000, 122229 / 25000000, 651889 / 100000000, 434593 / 50000000, 231783 / 20000000, 77261 / 5000000, 1030147 / 50000000, 2747059 / 100000000],
        B' := 25599 / 40,
        cert := { m := 1279, r := 19 / 20, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (59 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (57 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (63 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (493 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (293 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (413 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (144 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (188 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (937 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (113 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (287 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (877 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (61 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (16) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (199 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (239 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (657 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (88 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (49 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (321 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (40) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (223 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (391 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (299 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (833 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (531 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (171 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (187 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (657 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (841 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (271 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (593 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (104) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 3), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (61 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (197 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (431 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 3), .pdd (46 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (81 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (521 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 8275900000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 11 / 250, 109 / 2000, 263 / 4000, 39 / 500, 73 / 800, 53 / 500, 489 / 4000, 141 / 1000, 163 / 1000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20567 / 10000000, 5493 / 2000000, 36621 / 10000000, 48829 / 10000000, 32553 / 5000000, 86809 / 10000000, 57873 / 5000000, 19291 / 1250000, 205771 / 10000000, 137181 / 5000000],
        B' := 124289 / 200,
        cert := { m := 1242, r := 89 / 100, t := 8 }
      },
      closures := [
        ((1, 15), .pdd (57 / 50) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((1, 16), .pdd (5 / 4) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (241 / 100) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 13), .pdd (131 / 50) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 14), .pdd (147 / 50) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i5_r4_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w21_8 chain_18_P_i5_r4 = true := by
  decide +kernel

def chain_18_P_i5_r5 : WIntervalChainRat := {
  r := 5,
  X := 185544000 / 22237,
  Dcell := 4295,
  W_lo := 39 / 16,
  W_hi := 21 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 152903 / 200,
    cert := { m := 1529, r := 3 / 100, t := 2 }
  },
  steps := [
    {
      lamPrev := 5195100000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 13 / 400, 41 / 1000, 51 / 1000, 127 / 2000, 8 / 125, 161 / 2000, 161 / 2000, 51 / 500],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 1569343 / 100000000],
        B' := 14513 / 20,
        cert := { m := 1451, r := 3 / 10, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (991 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (57 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (83 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (231 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (147 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (229 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (333 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (53 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (519 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (109 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (689 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (921 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (787 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (867 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (71 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (173 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (5 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (409 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (997 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (377 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (427 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 69237000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 41 / 2000, 33 / 1000, 43 / 1000, 109 / 2000, 8 / 125, 39 / 500, 73 / 800, 13 / 125, 13 / 125, 129 / 1000],
        ds := [3419 / 100000000, 28977 / 100000000, 58091 / 50000000, 15491 / 10000000, 206547 / 100000000, 275397 / 100000000, 367197 / 100000000, 489597 / 100000000, 652797 / 100000000, 870397 / 100000000, 116053 / 10000000, 2329767 / 100000000],
        B' := 134127 / 200,
        cert := { m := 1341, r := 27 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (29 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (943 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (81 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (199 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (39 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (13 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (223 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (311 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (87 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (581 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (91 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (151 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (227 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (317 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (887 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (431 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (162 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (973 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (153 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (361 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (691 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (86 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (823 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (137 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (162 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (62 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (103 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (123 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (58 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (223 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (102 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (321 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (153 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (231 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 153330000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 7 / 400, 13 / 500, 69 / 2000, 11 / 250, 109 / 2000, 263 / 4000, 39 / 500, 73 / 800, 53 / 500, 489 / 4000, 141 / 1000],
        ds := [1439 / 10000000, 1351 / 1250000, 3697 / 2500000, 20567 / 10000000, 27721 / 10000000, 18481 / 5000000, 49283 / 10000000, 65711 / 10000000, 17523 / 2000000, 5841 / 500000, 1947 / 125000, 649 / 31250],
        B' := 62363 / 100,
        cert := { m := 1247, r := 13 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (969 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (54 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (151 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (183 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (108 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (529 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (641 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (188 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (91 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (951 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (147 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (86 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (104 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((7, 6), .pdd (20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (299 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (203 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (103 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (125 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (733 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (141 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (65) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (114) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (170) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (231) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (223 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (103) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (180) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (270) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 3), .pdd (64 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (649 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (150) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (262) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 826480000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 11 / 250, 109 / 2000, 263 / 4000, 39 / 500, 73 / 800, 53 / 500, 489 / 4000, 141 / 1000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20567 / 10000000, 27721 / 10000000, 18481 / 5000000, 49283 / 10000000, 65711 / 10000000, 17523 / 2000000, 5841 / 500000, 1947 / 125000, 649 / 31250],
        B' := 123659 / 200,
        cert := { m := 1236, r := 59 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (73 / 125) { m := 1247, r := 0, t := 1 } 624 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i5_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w21_8 chain_18_P_i5_r5 = true := by
  decide +kernel

def chain_18_P_i5_r6 : WIntervalChainRat := {
  r := 6,
  X := 210254400 / 973,
  Dcell := 73005,
  W_lo := 39 / 16,
  W_hi := 21 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000],
    B' := 7537 / 10,
    cert := { m := 1507, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 1025500000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 29 / 2000, 1 / 40, 33 / 1000, 17 / 400, 51 / 1000, 127 / 2000, 157 / 2000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 68757 / 100000000, 128769 / 100000000, 171693 / 100000000, 57231 / 25000000, 19077 / 6250000, 6359 / 1562500, 108527 / 20000000, 361757 / 50000000, 489951 / 50000000],
        B' := 27679 / 40,
        cert := { m := 1383, r := 19 / 20, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (187 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (467 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (337 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (119 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (899 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (301 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (487 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (73 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (199 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (379 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (167 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (343 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (107 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (64 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (146 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (111 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (701 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (16) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (191 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1077600000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 13 / 500, 69 / 2000, 11 / 250, 109 / 2000, 263 / 4000, 39 / 500, 73 / 800, 53 / 500, 489 / 4000],
        ds := [3599 / 100000000, 27997 / 25000000, 38621 / 25000000, 205979 / 100000000, 35311 / 12500000, 376651 / 100000000, 251101 / 50000000, 669603 / 100000000, 178561 / 20000000, 1190407 / 100000000, 158721 / 10000000],
        B' := 125721 / 200,
        cert := { m := 1257, r := 21 / 100, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (191 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (42 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (217 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (16 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (23 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (319 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (106 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (27 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (166 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (187 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (527 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (729 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (97 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (128 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (397 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (31 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (103 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (131 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (23 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (103 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (159 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (45 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (311 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (413 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (39 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (151 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (85 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (589 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (869 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (39 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (349 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (541 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (381 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (87 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (73 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (164 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (293 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (454 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (689 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (231 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (519 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (927 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 943130000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 11 / 250, 109 / 2000, 263 / 4000, 39 / 500, 73 / 800, 53 / 500, 489 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20567 / 10000000, 3531 / 1250000, 7533 / 2000000, 2511 / 500000, 837 / 125000, 279 / 31250, 186 / 15625, 158721 / 10000000],
        B' := 61153 / 100,
        cert := { m := 1223, r := 3 / 50, t := 2 }
      },
      closures := [
        ((1, 15), .pdd (797 / 1000) { m := 1257, r := 0, t := 1 } 629 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (73 / 50) { m := 1257, r := 0, t := 1 } 629 0 0 1),
        ((2, 13), .pdd (173 / 100) { m := 1257, r := 0, t := 1 } 629 0 0 1),
        ((2, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i5_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w21_8 chain_18_P_i5_r6 = true := by
  decide +kernel

def chain_18_P_i5_r7 : WIntervalChainRat := {
  r := 7,
  X := 804220488 / 145,
  Dcell := 1241081,
  W_lo := 39 / 16,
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
        Rs := [1 / 342, 7 / 1000, 7 / 400, 57 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 73 / 1000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 88557 / 50000000, 236153 / 100000000, 314871 / 100000000, 104957 / 25000000, 559771 / 100000000, 373181 / 50000000, 19903 / 2000000],
        B' := 65309 / 100,
        cert := { m := 1306, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (197 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (207 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (459 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (88 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (109 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (91 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (277 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (79 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (134 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (98 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (299 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (447 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (149 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (859 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (227 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (99 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (467 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (207 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (829 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (321 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (212 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 9486600000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 11 / 250, 109 / 2000, 263 / 4000, 39 / 500, 73 / 800, 53 / 500],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20567 / 10000000, 7249 / 2500000, 19331 / 5000000, 1031 / 200000, 34367 / 5000000, 45823 / 5000000, 24439 / 2000000],
        B' := 120407 / 200,
        cert := { m := 1204, r := 7 / 100, t := 2 }
      },
      closures := [
        ((1, 15), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (141 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (63 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (87 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (327 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (186 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (208 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (117 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (14) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (163 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (43 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (267 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (32) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (186 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (423 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (178 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (228 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (284 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (679 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (79) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (449 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (553 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (143 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (183 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (114) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (136) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (159) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (105) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (135) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (173) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (216) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (258) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (131) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (188) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (243) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (311) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (387) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (130) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (221) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (315) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (408) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (522) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i5_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w21_8 chain_18_P_i5_r7 = true := by
  decide +kernel

def chain_18_P_i5_r8 : WIntervalChainRat := {
  r := 8,
  X := 352035914400 / 2281,
  Dcell := 27163265,
  W_lo := 39 / 16,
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
        Rs := [1 / 342, 11 / 1000, 23 / 1000, 69 / 2000, 11 / 250, 109 / 2000, 263 / 4000, 39 / 500, 73 / 800],
        ds := [3419 / 100000000, 1799 / 4000000, 163183 / 100000000, 5627 / 2500000, 300107 / 100000000, 400143 / 100000000, 133381 / 25000000, 355683 / 50000000, 118561 / 12500000],
        B' := 15381 / 25,
        cert := { m := 1230, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (929 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (163 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 9), .pdd (23 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (71 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (89 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (223 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (123 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (21 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (13 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (116 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (157 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (407 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (131 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (261 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (447 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (689 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (493 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (133 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (53 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (66 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (131 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (897 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (69 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (99 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (201 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (499 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (991 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (17) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (131 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (53 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (361 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (179 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (89 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (152 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i5_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w21_8 chain_18_P_i5_r8 = true := by
  decide +kernel

def chain_18_P_i5_r9 : WIntervalChainRat := {
  r := 9,
  X := 9974350821600 / 2977,
  Dcell := 461775501,
  W_lo := 39 / 16,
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
        Rs := [7 / 2000, 17 / 1000, 13 / 500, 69 / 2000, 11 / 250, 109 / 2000, 263 / 4000, 39 / 500],
        ds := [4899 / 100000000, 3459 / 3125000, 38621 / 25000000, 205979 / 100000000, 29827 / 10000000, 100887 / 25000000, 107613 / 20000000, 35871 / 5000000],
        B' := 59079 / 100,
        cert := { m := 1181, r := 29 / 50, t := 6 }
      },
      closures := [
        ((1, 17), .pdd (481 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (28 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (39 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (179 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (127 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (177 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (233 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (147 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (719 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (77 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (29 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (809 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (27 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (121 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (817 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (86 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (113 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (143 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (487 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (973 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (82 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (247 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (69 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (227 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (461 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (92 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (311 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (234 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (653 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i5_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w21_8 chain_18_P_i5_r9 = true := by
  decide +kernel

def chain_18_P_i5_r10 : WIntervalChainRat := {
  r := 10,
  X := 85384068245568 / 325,
  Dcell := 16470692177,
  W_lo := 39 / 16,
  W_hi := 21 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000],
    B' := 135953 / 200,
    cert := { m := 1359, r := 53 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 51484000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 7 / 400, 13 / 500, 69 / 2000, 11 / 250, 109 / 2000, 263 / 4000],
        ds := [2249 / 10000000, 9999 / 10000000, 3697 / 2500000, 20567 / 10000000, 29827 / 10000000, 10229 / 2500000, 10911 / 2000000],
        B' := 57297 / 100,
        cert := { m := 1145, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (961 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (59 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (7 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (58 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (261 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (463 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (537 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (311 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (198 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (97 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (21 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (181 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (111 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (263 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (153 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (112 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (151 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (77 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (471 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (559 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (187 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (307 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (449 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (303 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (386 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (189 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i5_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w21_8 chain_18_P_i5_r10 = true := by
  decide +kernel

def chain_18_P_i5_r11 : WIntervalChainRat := {
  r := 11,
  X := 4441637761469236800 / 5333,
  Dcell := 34271896307633,
  W_lo := 39 / 16,
  W_hi := 21 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000],
    B' := 17331 / 25,
    cert := { m := 1386, r := 12 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 151050000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 7 / 400, 13 / 500, 69 / 2000, 11 / 250, 109 / 2000],
        ds := [1209 / 10000000, 5519 / 5000000, 3697 / 2500000, 20567 / 10000000, 29827 / 10000000, 8273 / 2000000],
        B' := 30161 / 50,
        cert := { m := 1206, r := 11 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (479 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (131 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (31 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (103 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (283 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (477 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (421 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (279 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (679 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (481 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (127 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (161 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (98 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (927 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (72 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (102 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (271 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (171 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (417 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i5_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w21_8 chain_18_P_i5_r11 = true := by
  decide +kernel

def caps_18_w23_8_pairs : List (ℕ × ℕ) :=
  [(7, 800), (7, 400), (13, 500), (69, 2000), (7, 160), (27, 500), (261, 4000), (309, 4000), (181, 2000), (21, 200), (243, 2000), (7, 50), (647, 4000), (47, 250), (177, 800), (267, 1000), (0, 1)]
def caps_18_w23_8 : List ℚ := ratCapsToList caps_18_w23_8_pairs
theorem caps_18_w23_8_ok : checkRatCapsNatDyadic 18 2048 23 8 caps_18_w23_8_pairs = true := by
  decide +kernel

def chain_18_P_i6_r4 : WIntervalChainRat := {
  r := 4,
  X := 33120 / 131,
  Dcell := 253,
  W_lo := 21 / 8,
  W_hi := 23 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133, 13 / 114],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000, 389029 / 20000000],
    B' := 1537 / 2,
    cert := { m := 1537, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 15733000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 21 / 2000, 21 / 1000, 29 / 1000, 41 / 1000, 51 / 1000, 23 / 400, 127 / 2000, 161 / 2000, 161 / 2000, 23 / 250, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 28761 / 100000000, 90411 / 100000000, 30137 / 25000000, 160731 / 100000000, 53577 / 25000000, 57149 / 20000000, 190497 / 50000000, 507993 / 100000000, 27093 / 4000000, 9031 / 1000000, 907909 / 50000000],
        B' := 74311 / 100,
        cert := { m := 1486, r := 11 / 50, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (39 / 40) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (229 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (11 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (157 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (949 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (49 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (351 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (283 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (893 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (117 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (837 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (107 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (271 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (871 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (3) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (761 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (263 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (181 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (817 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (23 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 936370000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 200, 27 / 1000, 73 / 2000, 101 / 2000, 121 / 2000, 127 / 2000, 161 / 2000, 83 / 1000, 13 / 125, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 2333 / 3125000, 20333 / 20000000, 67777 / 50000000, 180739 / 100000000, 120493 / 50000000, 64263 / 20000000, 21421 / 5000000, 571227 / 100000000, 761637 / 100000000, 253879 / 25000000, 677011 / 50000000],
        B' := 36383 / 50,
        cert := { m := 1455, r := 8 / 25, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (493 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (37 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (919 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (149 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (309 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (104 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (113 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (67 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (199 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (111 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (877 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (281 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (209 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (241 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (521 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (951 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (129 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (779 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (823 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (104 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (431 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 168300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 7 / 1000, 7 / 400, 63 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 309 / 4000, 83 / 1000, 13 / 125, 13 / 125, 59 / 500, 279 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 73691 / 50000000, 19651 / 10000000, 131007 / 50000000, 349353 / 100000000, 93161 / 20000000, 310537 / 50000000, 828099 / 100000000, 276033 / 25000000, 92011 / 6250000, 1107139 / 50000000],
        B' := 137503 / 200,
        cert := { m := 1375, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 15), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (117 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (917 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (13 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (209 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (74 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (99 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (257 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (319 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (169 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (331 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (561 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (857 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (123 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (301 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (591 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (153 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (177 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (118 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (11 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (77 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (236 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (77 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (979 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (637 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1944800000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 125, 13 / 500, 69 / 2000, 7 / 160, 27 / 500, 261 / 4000, 309 / 4000, 181 / 2000, 21 / 200, 243 / 2000, 7 / 50, 647 / 4000],
        ds := [3419 / 100000000, 9897 / 10000000, 152309 / 100000000, 203079 / 100000000, 67693 / 25000000, 36103 / 10000000, 240687 / 50000000, 80229 / 12500000, 26743 / 3125000, 228207 / 20000000, 1521381 / 100000000, 2028509 / 100000000, 2704679 / 100000000],
        B' := 15998 / 25,
        cert := { m := 1279, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (59 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (57 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (63 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (493 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (293 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (417 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (581 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (38 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (947 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (117 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (447 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (25 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (163 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (203 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (122 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (669 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (117 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (179 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (327 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (407 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (21 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (229 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (401 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (613 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (171 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (549 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (177 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (387 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (679 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (104) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (861 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (277 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (607 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (106) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 3), .pdd (143 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (63 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (203 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (444 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 3), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (167 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (539 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 9819500000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 7 / 160, 27 / 500, 261 / 4000, 309 / 4000, 181 / 2000, 21 / 200, 243 / 2000, 7 / 50, 647 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 5069 / 2500000, 5407 / 2000000, 36047 / 10000000, 48063 / 10000000, 16021 / 2500000, 42723 / 5000000, 14241 / 1250000, 4747 / 312500, 202539 / 10000000, 67513 / 2500000],
        B' := 124253 / 200,
        cert := { m := 1242, r := 53 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (109 / 100) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((1, 16), .pdd (6 / 5) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (229 / 100) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 13), .pdd (251 / 100) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 14), .pdd (141 / 50) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i6_r4_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w23_8 chain_18_P_i6_r4 = true := by
  decide +kernel

def chain_18_P_i6_r5 : WIntervalChainRat := {
  r := 5,
  X := 556632000 / 72539,
  Dcell := 4295,
  W_lo := 21 / 8,
  W_hi := 23 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 19094 / 25,
    cert := { m := 1527, r := 13 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 5195100000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 13 / 400, 41 / 1000, 51 / 1000, 127 / 2000, 8 / 125, 161 / 2000, 161 / 2000, 51 / 500],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 1569343 / 100000000],
        B' := 144979 / 200,
        cert := { m := 1449, r := 79 / 100, t := 8 }
      },
      closures := [
        ((3, 14), .pdd (991 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (57 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (83 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (231 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (147 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (229 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (333 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (53 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (519 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (109 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (689 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (921 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (787 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (867 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (71 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (173 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (5 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (409 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (997 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (377 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (427 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 69237000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 41 / 2000, 33 / 1000, 43 / 1000, 27 / 500, 8 / 125, 309 / 4000, 181 / 2000, 13 / 125, 13 / 125, 129 / 1000],
        ds := [3419 / 100000000, 28977 / 100000000, 58091 / 50000000, 15491 / 10000000, 206547 / 100000000, 275397 / 100000000, 367197 / 100000000, 489597 / 100000000, 652797 / 100000000, 870397 / 100000000, 116053 / 10000000, 2329767 / 100000000],
        B' := 133977 / 200,
        cert := { m := 1339, r := 77 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (29 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (943 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (81 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (199 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (39 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (13 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (223 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (311 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (87 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (581 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (97 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (93 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (77 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (463 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (323 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (181 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (431 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (162 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (973 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (157 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (371 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (71 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (59 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (177 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (169 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (281 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (133 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (127 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (211 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (123 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (58 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (223 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (102 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (321 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (153 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (231 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 153330000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 7 / 400, 13 / 500, 69 / 2000, 7 / 160, 27 / 500, 261 / 4000, 309 / 4000, 181 / 2000, 21 / 200, 243 / 2000, 7 / 50],
        ds := [1439 / 10000000, 1351 / 1250000, 3697 / 2500000, 32 / 15625, 27307 / 10000000, 3641 / 1000000, 48547 / 10000000, 6473 / 1000000, 86307 / 10000000, 115077 / 10000000, 38359 / 2500000, 102291 / 5000000],
        B' := 124799 / 200,
        cert := { m := 1247, r := 99 / 100, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (969 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (54 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (151 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (183 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (108 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (529 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (641 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (188 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (91 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (961 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (61 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (74 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (87 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (21) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((7, 6), .pdd (102 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (61 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (413 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (105 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (637 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (747 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (291 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (336 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (118) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (176) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (239) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (457 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (105) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (185) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (276) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 3), .pdd (66 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (334 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (154) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (270) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 936110000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 7 / 160, 27 / 500, 261 / 4000, 309 / 4000, 181 / 2000, 21 / 200, 243 / 2000, 7 / 50],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 32 / 15625, 27307 / 10000000, 3641 / 1000000, 48547 / 10000000, 6473 / 1000000, 86307 / 10000000, 115077 / 10000000, 38359 / 2500000, 102291 / 5000000],
        B' := 123733 / 200,
        cert := { m := 1237, r := 33 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (73 / 125) { m := 1247, r := 0, t := 1 } 624 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i6_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w23_8 chain_18_P_i6_r5 = true := by
  decide +kernel

def chain_18_P_i6_r6 : WIntervalChainRat := {
  r := 6,
  X := 105127200 / 529,
  Dcell := 73005,
  W_lo := 21 / 8,
  W_hi := 23 / 8,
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
        Rs := [1 / 342, 2 / 323, 29 / 2000, 1 / 40, 33 / 1000, 17 / 400, 51 / 1000, 127 / 2000, 157 / 2000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 68757 / 100000000, 128769 / 100000000, 171693 / 100000000, 57231 / 25000000, 19077 / 6250000, 6359 / 1562500, 108527 / 20000000, 361757 / 50000000, 489951 / 50000000],
        B' := 34561 / 50,
        cert := { m := 1382, r := 11 / 25, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (187 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (467 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (337 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (119 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (899 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (301 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (487 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (73 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (199 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (379 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (167 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (343 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (107 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (64 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (146 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (111 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (701 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (16) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (191 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1077600000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 13 / 500, 69 / 2000, 7 / 160, 27 / 500, 261 / 4000, 309 / 4000, 181 / 2000, 21 / 200, 243 / 2000],
        ds := [3599 / 100000000, 27997 / 25000000, 38621 / 25000000, 205979 / 100000000, 139367 / 50000000, 185823 / 50000000, 61941 / 12500000, 20647 / 3125000, 880939 / 100000000, 587293 / 50000000, 313223 / 20000000],
        B' := 125739 / 200,
        cert := { m := 1257, r := 39 / 100, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (191 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (42 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (217 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (16 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (23 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (319 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (106 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (27 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (166 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (189 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (133 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (737 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (49 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (25 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (261 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (809 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (79 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (21) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (267 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (293 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (21 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (81 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (229 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (317 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (421 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (31) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (437 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (121 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (223 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (179 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (111 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (391 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (151 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (339 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (303 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (939 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (141 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (118 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (531 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (95) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1035800000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 7 / 160, 27 / 500, 261 / 4000, 309 / 4000, 181 / 2000, 21 / 200, 243 / 2000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20567 / 10000000, 871 / 312500, 37163 / 10000000, 49551 / 10000000, 66069 / 10000000, 88093 / 10000000, 58729 / 5000000, 156611 / 10000000],
        B' := 30581 / 50,
        cert := { m := 1223, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (787 / 1000) { m := 1257, r := 0, t := 1 } 629 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (36 / 25) { m := 1257, r := 0, t := 1 } 629 0 0 1),
        ((2, 13), .pdd (171 / 100) { m := 1257, r := 0, t := 1 } 629 0 0 1),
        ((2, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i6_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w23_8 chain_18_P_i6_r6 = true := by
  decide +kernel

def chain_18_P_i6_r7 : WIntervalChainRat := {
  r := 7,
  X := 1116972900 / 217,
  Dcell := 1241081,
  W_lo := 21 / 8,
  W_hi := 23 / 8,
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
        Rs := [1 / 342, 7 / 1000, 7 / 400, 57 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 73 / 1000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 88557 / 50000000, 236153 / 100000000, 314871 / 100000000, 104957 / 25000000, 559771 / 100000000, 373181 / 50000000, 19903 / 2000000],
        B' := 32621 / 50,
        cert := { m := 1304, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (197 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (207 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (459 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (88 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (109 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (91 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (277 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (79 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (134 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (98 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (299 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (447 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (149 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (859 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (227 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (99 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (467 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (207 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (829 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (321 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (212 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 9486600000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 7 / 160, 27 / 500, 261 / 4000, 309 / 4000, 181 / 2000, 21 / 200],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20567 / 10000000, 28387 / 10000000, 757 / 200000, 50467 / 10000000, 6729 / 1000000, 89721 / 10000000, 119629 / 10000000],
        B' := 60251 / 100,
        cert := { m := 1205, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 15), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (141 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (63 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (87 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (327 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (186 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (208 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (117 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (14) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (163 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (217 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (27) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (323 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (188 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (427 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (363 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (93 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (579 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (693 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (161 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (458 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (563 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (729 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (466 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (116) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (139) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (162) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (107) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (139) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (178) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (222) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (265) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (135) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (193) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (249) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (319) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (397) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (134) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (228) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (326) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (421) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (539) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i6_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w23_8 chain_18_P_i6_r7 = true := by
  decide +kernel

def chain_18_P_i6_r8 : WIntervalChainRat := {
  r := 8,
  X := 352035914400 / 2281,
  Dcell := 27163265,
  W_lo := 21 / 8,
  W_hi := 23 / 8,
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
        Rs := [1 / 342, 11 / 1000, 23 / 1000, 69 / 2000, 7 / 160, 27 / 500, 261 / 4000, 309 / 4000, 181 / 2000],
        ds := [3419 / 100000000, 1799 / 4000000, 163183 / 100000000, 44229 / 20000000, 14743 / 5000000, 393147 / 100000000, 524197 / 100000000, 69893 / 10000000, 931907 / 100000000],
        B' := 61619 / 100,
        cert := { m := 1232, r := 19 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (929 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (163 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 9), .pdd (23 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (71 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (89 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (223 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (53 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (82 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (469 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (127 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (411 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (67 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (133 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (91 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (703 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (101 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (269 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (267 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (457 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (141 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (101 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (207 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (513 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (87 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (269 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (109 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (37 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (919 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (91 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (156 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i6_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w23_8 chain_18_P_i6_r8 = true := by
  decide +kernel

def chain_18_P_i6_r9 : WIntervalChainRat := {
  r := 9,
  X := 9974350821600 / 2977,
  Dcell := 461775501,
  W_lo := 21 / 8,
  W_hi := 23 / 8,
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
        Rs := [7 / 2000, 17 / 1000, 13 / 500, 69 / 2000, 7 / 160, 27 / 500, 261 / 4000, 309 / 4000],
        ds := [4899 / 100000000, 3459 / 3125000, 38621 / 25000000, 205979 / 100000000, 36187 / 12500000, 197177 / 50000000, 262903 / 50000000, 28043 / 4000000],
        B' := 14792 / 25,
        cert := { m := 1183, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (481 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (28 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (39 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (179 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (127 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (177 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (233 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (147 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (719 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (389 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (293 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (817 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (247 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (833 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (63 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (231 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (291 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (124 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (991 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (167 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (126 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (176 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (463 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (947 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (189 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (319 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (481 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (671 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i6_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w23_8 chain_18_P_i6_r9 = true := by
  decide +kernel

def chain_18_P_i6_r10 : WIntervalChainRat := {
  r := 10,
  X := 142306780409280 / 589,
  Dcell := 16470692177,
  W_lo := 21 / 8,
  W_hi := 23 / 8,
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
        Rs := [3 / 400, 7 / 400, 13 / 500, 69 / 2000, 7 / 160, 27 / 500, 261 / 4000],
        ds := [2249 / 10000000, 9999 / 10000000, 3697 / 2500000, 20567 / 10000000, 28949 / 10000000, 40073 / 10000000, 53657 / 10000000],
        B' := 28641 / 50,
        cert := { m := 1145, r := 16 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (961 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (59 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (7 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (58 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (261 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (463 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (537 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (311 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (198 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (97 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (53 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (143 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (183 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (112 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (133 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (114 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (154 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (196 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (48) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (57) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (19) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (313 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (229 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (617 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (787 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (963 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i6_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w23_8 chain_18_P_i6_r10 = true := by
  decide +kernel

def chain_18_P_i6_r11 : WIntervalChainRat := {
  r := 11,
  X := 2220818880734618400 / 2899,
  Dcell := 34271896307633,
  W_lo := 21 / 8,
  W_hi := 23 / 8,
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
        Rs := [11 / 2000, 7 / 400, 13 / 500, 69 / 2000, 7 / 160, 27 / 500],
        ds := [1209 / 10000000, 5519 / 5000000, 3697 / 2500000, 20567 / 10000000, 28949 / 10000000, 40073 / 10000000],
        B' := 24121 / 40,
        cert := { m := 1206, r := 1 / 20, t := 2 }
      },
      closures := [
        ((1, 16), .pdd (479 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (131 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (31 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (103 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (283 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (477 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (421 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (279 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (343 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (971 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (129 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (163 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (99 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (189 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (147 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (104 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (138 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (349 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (85 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i6_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w23_8 chain_18_P_i6_r11 = true := by
  decide +kernel

def caps_18_w25_8_pairs : List (ℕ × ℕ) :=
  [(7, 800), (7, 400), (13, 500), (69, 2000), (87, 2000), (43, 800), (259, 4000), (307, 4000), (359, 4000), (417, 4000), (241, 2000), (139, 1000), (321, 2000), (747, 4000), (879, 4000), (531, 2000), (0, 1)]
def caps_18_w25_8 : List ℚ := ratCapsToList caps_18_w25_8_pairs
theorem caps_18_w25_8_ok : checkRatCapsNatDyadic 18 2048 25 8 caps_18_w25_8_pairs = true := by
  decide +kernel

def chain_18_P_i7_r4 : WIntervalChainRat := {
  r := 4,
  X := 36432 / 181,
  Dcell := 253,
  W_lo := 23 / 8,
  W_hi := 25 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133, 13 / 114],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000, 389029 / 20000000],
    B' := 15329 / 20,
    cert := { m := 1532, r := 9 / 10, t := 6 }
  },
  steps := [
    {
      lamPrev := 15733000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 21 / 2000, 21 / 1000, 29 / 1000, 41 / 1000, 51 / 1000, 23 / 400, 127 / 2000, 161 / 2000, 161 / 2000, 23 / 250, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 28761 / 100000000, 90411 / 100000000, 30137 / 25000000, 160731 / 100000000, 53577 / 25000000, 57149 / 20000000, 190497 / 50000000, 507993 / 100000000, 27093 / 4000000, 9031 / 1000000, 907909 / 50000000],
        B' := 148211 / 200,
        cert := { m := 1482, r := 11 / 100, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (39 / 40) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (229 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (11 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (157 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (949 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (49 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (351 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (283 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (893 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (117 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (837 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (107 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (271 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (871 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (3) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (761 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (263 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (181 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (817 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (23 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 936370000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 200, 27 / 1000, 73 / 2000, 101 / 2000, 121 / 2000, 127 / 2000, 161 / 2000, 83 / 1000, 13 / 125, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 2333 / 3125000, 20333 / 20000000, 67777 / 50000000, 180739 / 100000000, 120493 / 50000000, 64263 / 20000000, 21421 / 5000000, 571227 / 100000000, 761637 / 100000000, 253879 / 25000000, 677011 / 50000000],
        B' := 72561 / 100,
        cert := { m := 1451, r := 11 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (493 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (37 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (919 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (149 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (309 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (104 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (113 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (67 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (199 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (111 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (877 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (281 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (209 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (241 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (521 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (951 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (129 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (779 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (823 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (104 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (431 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 168300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 7 / 1000, 7 / 400, 63 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 307 / 4000, 83 / 1000, 13 / 125, 13 / 125, 59 / 500, 279 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 73691 / 50000000, 19651 / 10000000, 131007 / 50000000, 349353 / 100000000, 93161 / 20000000, 310537 / 50000000, 828099 / 100000000, 276033 / 25000000, 92011 / 6250000, 1107139 / 50000000],
        B' := 137093 / 200,
        cert := { m := 1370, r := 93 / 100, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (117 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (917 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (13 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (209 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (74 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (99 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (257 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (319 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (169 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (331 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (561 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (857 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (5 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (307 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (301 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (177 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (118 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (11 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (77 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (236 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (77 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (979 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (637 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1944800000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 125, 13 / 500, 69 / 2000, 87 / 2000, 43 / 800, 259 / 4000, 307 / 4000, 359 / 4000, 417 / 4000, 241 / 2000, 139 / 1000, 321 / 2000],
        ds := [3419 / 100000000, 9897 / 10000000, 7497 / 5000000, 199921 / 100000000, 133281 / 50000000, 44427 / 12500000, 473889 / 100000000, 157963 / 25000000, 84247 / 10000000, 561647 / 50000000, 748863 / 50000000, 1996969 / 100000000, 1331313 / 50000000],
        B' := 31971 / 50,
        cert := { m := 1278, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (59 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (57 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (63 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (493 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (293 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (421 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (587 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (767 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (239 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (591 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (903 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (63 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (82 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (41 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (123 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (341 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (183 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (51 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (333 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (83 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (47 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (206 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (63) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (439 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (563 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (181 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (397 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (348 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (106) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (889 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (143 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (313 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (110) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (13) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (209 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (183 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 3), .pdd (197 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (173 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (559 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 11667000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 87 / 2000, 43 / 800, 259 / 4000, 307 / 4000, 359 / 4000, 417 / 4000, 241 / 2000, 139 / 1000, 321 / 2000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 3991 / 2000000, 26607 / 10000000, 35477 / 10000000, 47303 / 10000000, 63071 / 10000000, 16819 / 2000000, 112127 / 10000000, 149503 / 10000000, 99669 / 5000000, 33223 / 1250000],
        B' := 12413 / 20,
        cert := { m := 1241, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (51 / 50) { m := 1278, r := 0, t := 1 } 640 0 0 1),
        ((1, 16), .pdd (28 / 25) { m := 1278, r := 0, t := 1 } 640 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (21 / 10) { m := 1278, r := 0, t := 1 } 640 0 0 1),
        ((2, 13), .pdd (231 / 100) { m := 1278, r := 0, t := 1 } 640 0 0 1),
        ((2, 14), .pdd (261 / 100) { m := 1278, r := 0, t := 1 } 640 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i7_r4_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_8 chain_18_P_i7_r4 = true := by
  decide +kernel

def chain_18_P_i7_r5 : WIntervalChainRat := {
  r := 5,
  X := 556632000 / 81493,
  Dcell := 4295,
  W_lo := 23 / 8,
  W_hi := 25 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 76271 / 100,
    cert := { m := 1525, r := 21 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 5195100000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 13 / 400, 41 / 1000, 51 / 1000, 127 / 2000, 8 / 125, 161 / 2000, 161 / 2000, 51 / 500],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 1569343 / 100000000],
        B' := 14477 / 20,
        cert := { m := 1447, r := 7 / 10, t := 6 }
      },
      closures := [
        ((3, 14), .pdd (991 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (57 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (83 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (231 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (147 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (229 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (333 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (53 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (519 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (109 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (689 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (921 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (787 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (867 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (71 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (173 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (5 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (409 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (997 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (377 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (427 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 69237000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 41 / 2000, 33 / 1000, 43 / 1000, 43 / 800, 8 / 125, 307 / 4000, 359 / 4000, 13 / 125, 13 / 125, 129 / 1000],
        ds := [3419 / 100000000, 28977 / 100000000, 58091 / 50000000, 15491 / 10000000, 206547 / 100000000, 275397 / 100000000, 367197 / 100000000, 489597 / 100000000, 652797 / 100000000, 870397 / 100000000, 116053 / 10000000, 2329767 / 100000000],
        B' := 133767 / 200,
        cert := { m := 1337, r := 67 / 100, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (29 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (943 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (81 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (199 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (39 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (13 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (223 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (311 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (87 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (581 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (979 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (311 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (467 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (653 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (913 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (431 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (162 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (973 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (8 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (189 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (723 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (18) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (867 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (683 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (131 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (217 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (123 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (58 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (223 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (102 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (321 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (153 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (231 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 153330000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 7 / 400, 13 / 500, 69 / 2000, 87 / 2000, 43 / 800, 259 / 4000, 307 / 4000, 359 / 4000, 417 / 4000, 241 / 2000, 139 / 1000],
        ds := [1439 / 10000000, 1351 / 1250000, 3697 / 2500000, 10089 / 5000000, 3363 / 1250000, 35873 / 10000000, 47831 / 10000000, 2551 / 400000, 42517 / 5000000, 113379 / 10000000, 151173 / 10000000, 40313 / 2000000],
        B' := 12483 / 20,
        cert := { m := 1248, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (969 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (54 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (151 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (183 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (108 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (529 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (641 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (188 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (91 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (97 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (15) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (106 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((7, 6), .pdd (207 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (31) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (421 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (107 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (649 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (761 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (299 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (689 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (121) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (181) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (245) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (471 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (109) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (190) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (285) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (689 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (159) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (278) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1070100000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 87 / 2000, 43 / 800, 259 / 4000, 307 / 4000, 359 / 4000, 417 / 4000, 241 / 2000, 139 / 1000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 10089 / 5000000, 3363 / 1250000, 35873 / 10000000, 47831 / 10000000, 2551 / 400000, 42517 / 5000000, 113379 / 10000000, 151173 / 10000000, 40313 / 2000000],
        B' := 30941 / 50,
        cert := { m := 1237, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (287 / 500) { m := 1248, r := 0, t := 1 } 625 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i7_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_8 chain_18_P_i7_r5 = true := by
  decide +kernel

def chain_18_P_i7_r6 : WIntervalChainRat := {
  r := 6,
  X := 1892289600 / 10559,
  Dcell := 73005,
  W_lo := 23 / 8,
  W_hi := 25 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000],
    B' := 150403 / 200,
    cert := { m := 1504, r := 3 / 100, t := 2 }
  },
  steps := [
    {
      lamPrev := 1025500000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 29 / 2000, 1 / 40, 33 / 1000, 17 / 400, 51 / 1000, 127 / 2000, 157 / 2000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 68757 / 100000000, 128769 / 100000000, 171693 / 100000000, 57231 / 25000000, 19077 / 6250000, 6359 / 1562500, 108527 / 20000000, 361757 / 50000000, 489951 / 50000000],
        B' := 69029 / 100,
        cert := { m := 1380, r := 29 / 50, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (187 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (467 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (337 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (119 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (899 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (301 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (487 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (73 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (199 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (379 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (167 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (343 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (107 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (64 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (146 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (111 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (701 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (16) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (191 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1077600000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 13 / 500, 69 / 2000, 87 / 2000, 43 / 800, 259 / 4000, 307 / 4000, 359 / 4000, 417 / 4000, 241 / 2000],
        ds := [3599 / 100000000, 27997 / 25000000, 154023 / 100000000, 51341 / 25000000, 273819 / 100000000, 91273 / 25000000, 48679 / 10000000, 324527 / 50000000, 432703 / 50000000, 9231 / 800000, 3077 / 200000],
        B' := 31447 / 50,
        cert := { m := 1257, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 17), .pdd (191 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (42 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (217 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (16 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (23 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (319 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (106 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (27 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (166 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (381 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (537 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (186 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (989 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (63 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (527 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (817 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (159 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (106 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (27) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (597 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (33 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (233 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (323 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (429 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (102 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (158 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (89 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (308 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (183 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (103 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (184 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (57) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (803 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (461 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (31 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (347 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (621 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (963 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (182 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (122 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (274 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (98) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1180200000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 87 / 2000, 43 / 800, 259 / 4000, 307 / 4000, 359 / 4000, 417 / 4000, 241 / 2000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20533 / 10000000, 13689 / 5000000, 4563 / 1250000, 1521 / 312500, 507 / 78125, 676 / 78125, 115371 / 10000000, 38457 / 2500000],
        B' := 61183 / 100,
        cert := { m := 1223, r := 33 / 50, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (779 / 1000) { m := 1257, r := 0, t := 1 } 629 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (71 / 50) { m := 1257, r := 0, t := 1 } 629 0 0 1),
        ((2, 13), .pdd (169 / 100) { m := 1257, r := 0, t := 1 } 629 0 0 1),
        ((2, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i7_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_8 chain_18_P_i7_r6 = true := by
  decide +kernel

def chain_18_P_i7_r7 : WIntervalChainRat := {
  r := 7,
  X := 160844097600 / 34651,
  Dcell := 1241081,
  W_lo := 23 / 8,
  W_hi := 25 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000],
    B' := 147397 / 200,
    cert := { m := 1473, r := 97 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 126710000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 7 / 1000, 7 / 400, 57 / 2000, 41 / 1000, 51 / 1000, 127 / 2000, 73 / 1000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 88557 / 50000000, 236153 / 100000000, 314871 / 100000000, 104957 / 25000000, 559771 / 100000000, 373181 / 50000000, 19903 / 2000000],
        B' := 65149 / 100,
        cert := { m := 1302, r := 49 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (197 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (207 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (459 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (88 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (109 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (91 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (277 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (79 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (134 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (98 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (299 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (447 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (149 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (859 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (227 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (99 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (467 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (207 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (829 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (321 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (212 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 9486600000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 87 / 2000, 43 / 800, 259 / 4000, 307 / 4000, 359 / 4000, 417 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20567 / 10000000, 13967 / 5000000, 18623 / 5000000, 24831 / 5000000, 66217 / 10000000, 8829 / 1000000, 2943 / 250000],
        B' := 120489 / 200,
        cert := { m := 1204, r := 89 / 100, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (141 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (63 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (87 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (327 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (186 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (208 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (117 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (14) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (163 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (219 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (273 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (163 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (379 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (431 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (367 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (469 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (117 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (70) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (813 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (185 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (287 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (743 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (95) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (118) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (142) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (165) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (109) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (142) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (181) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (226) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (270) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (138) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (198) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (256) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (327) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (408) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 4), .pdd (137) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (234) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (334) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (432) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (553) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i7_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_8 chain_18_P_i7_r7 = true := by
  decide +kernel

def chain_18_P_i7_r8 : WIntervalChainRat := {
  r := 8,
  X := 352035914400 / 2281,
  Dcell := 27163265,
  W_lo := 23 / 8,
  W_hi := 25 / 8,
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
        Rs := [1 / 342, 11 / 1000, 23 / 1000, 69 / 2000, 87 / 2000, 43 / 800, 259 / 4000, 307 / 4000, 359 / 4000],
        ds := [3419 / 100000000, 1799 / 4000000, 32589 / 20000000, 10863 / 5000000, 3621 / 1250000, 386241 / 100000000, 514989 / 100000000, 171663 / 25000000, 57221 / 6250000],
        B' := 15429 / 25,
        cert := { m := 1234, r := 8 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (929 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (163 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 9), .pdd (23 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (71 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (89 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (223 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (5 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (43 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (331 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (237 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (641 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (83 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (27 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (269 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (23 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (71 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (137 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (11 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (137 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (136 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (931 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (72 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (103 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (21 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (261 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (52 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (89 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (137 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (28 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (19 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (943 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (187 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (321 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i7_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_8 chain_18_P_i7_r8 = true := by
  decide +kernel

def chain_18_P_i7_r9 : WIntervalChainRat := {
  r := 9,
  X := 9974350821600 / 2977,
  Dcell := 461775501,
  W_lo := 23 / 8,
  W_hi := 25 / 8,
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
        Rs := [7 / 2000, 17 / 1000, 13 / 500, 69 / 2000, 87 / 2000, 43 / 800, 259 / 4000, 307 / 4000],
        ds := [4899 / 100000000, 3459 / 3125000, 38621 / 25000000, 205979 / 100000000, 280771 / 100000000, 77797 / 20000000, 518647 / 100000000, 69153 / 10000000],
        B' := 59233 / 100,
        cert := { m := 1184, r := 33 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (481 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (28 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (39 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (179 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (127 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (177 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (233 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (147 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (719 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (393 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (148 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (413 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (137 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (499 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (841 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (127 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (177 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (233 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (147 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (253 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (101 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (17) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (257 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (179 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (236 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (193 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (193 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (65 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (49) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (683 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i7_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_8 chain_18_P_i7_r9 = true := by
  decide +kernel

def chain_18_P_i7_r10 : WIntervalChainRat := {
  r := 10,
  X := 2134601706139200 / 9797,
  Dcell := 16470692177,
  W_lo := 23 / 8,
  W_hi := 25 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000],
    B' := 16952 / 25,
    cert := { m := 1356, r := 4 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 51484000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 7 / 400, 13 / 500, 69 / 2000, 87 / 2000, 43 / 800, 259 / 4000],
        ds := [2249 / 10000000, 9999 / 10000000, 3697 / 2500000, 20567 / 10000000, 28077 / 10000000, 39429 / 10000000, 52573 / 10000000],
        B' := 114499 / 200,
        cert := { m := 1144, r := 99 / 100, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (961 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (59 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (7 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (58 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (261 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (463 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (537 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (311 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (198 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (97 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (29 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (113 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (269 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (79 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (23) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (311 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (198 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (97 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (115 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 6), .pdd (97 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (319 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (233 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (629 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (401 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (981 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i7_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_8 chain_18_P_i7_r10 = true := by
  decide +kernel

def chain_18_P_i7_r11 : WIntervalChainRat := {
  r := 11,
  X := 444163776146923680 / 643,
  Dcell := 34271896307633,
  W_lo := 23 / 8,
  W_hi := 25 / 8,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000],
    B' := 138311 / 200,
    cert := { m := 1383, r := 11 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 151050000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 7 / 400, 13 / 500, 69 / 2000, 87 / 2000, 43 / 800],
        ds := [1209 / 10000000, 5519 / 5000000, 3697 / 2500000, 20567 / 10000000, 28077 / 10000000, 9967 / 2500000],
        B' := 120483 / 200,
        cert := { m := 1204, r := 83 / 100, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (479 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (131 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (31 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (103 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (283 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (477 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (421 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (279 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (693 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (981 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (13) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (82 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (191 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (149 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (21) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (279 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (176 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (429 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i7_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w25_8 chain_18_P_i7_r11 = true := by
  decide +kernel

def caps_18_w59_16_pairs : List (ℕ × ℕ) :=
  [(7, 800), (7, 400), (13, 500), (69, 2000), (173, 4000), (53, 1000), (51, 800), (303, 4000), (177, 2000), (411, 4000), (19, 160), (137, 1000), (317, 2000), (737, 4000), (869, 4000), (1051, 4000), (0, 1)]
def caps_18_w59_16 : List ℚ := ratCapsToList caps_18_w59_16_pairs
theorem caps_18_w59_16_ok : checkRatCapsNatDyadic 18 2048 59 16 caps_18_w59_16_pairs = true := by
  decide +kernel

def chain_18_P_i8_r4 : WIntervalChainRat := {
  r := 4,
  X := 1311552 / 8123,
  Dcell := 253,
  W_lo := 25 / 8,
  W_hi := 59 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133, 13 / 114],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000, 389029 / 20000000],
    B' := 152893 / 200,
    cert := { m := 1528, r := 93 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 15733000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 21 / 2000, 21 / 1000, 29 / 1000, 41 / 1000, 51 / 1000, 23 / 400, 127 / 2000, 161 / 2000, 161 / 2000, 23 / 250, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 28761 / 100000000, 90411 / 100000000, 30137 / 25000000, 160731 / 100000000, 53577 / 25000000, 57149 / 20000000, 190497 / 50000000, 507993 / 100000000, 27093 / 4000000, 9031 / 1000000, 907909 / 50000000],
        B' := 29563 / 40,
        cert := { m := 1478, r := 3 / 20, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (39 / 40) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (229 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (11 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (157 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (949 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (49 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (351 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (283 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (893 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (117 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (837 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (107 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (271 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (871 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (3) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (761 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (263 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (181 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (817 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (23 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 936370000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 200, 27 / 1000, 73 / 2000, 101 / 2000, 121 / 2000, 127 / 2000, 161 / 2000, 83 / 1000, 13 / 125, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 2333 / 3125000, 20333 / 20000000, 67777 / 50000000, 180739 / 100000000, 120493 / 50000000, 64263 / 20000000, 21421 / 5000000, 571227 / 100000000, 761637 / 100000000, 253879 / 25000000, 677011 / 50000000],
        B' := 5789 / 8,
        cert := { m := 1447, r := 1 / 4, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (493 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (37 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (919 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (149 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (309 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (104 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (113 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (67 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (199 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (111 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (877 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (281 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (209 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (241 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (521 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (951 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (129 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (779 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (823 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (104 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (431 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 168300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 7 / 1000, 7 / 400, 63 / 2000, 41 / 1000, 51 / 1000, 51 / 800, 303 / 4000, 83 / 1000, 411 / 4000, 13 / 125, 59 / 500, 279 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 73691 / 50000000, 19651 / 10000000, 131007 / 50000000, 349353 / 100000000, 93161 / 20000000, 310537 / 50000000, 828099 / 100000000, 276033 / 25000000, 92011 / 6250000, 1107139 / 50000000],
        B' := 17087 / 25,
        cert := { m := 1366, r := 24 / 25, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (117 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (917 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (13 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (209 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (74 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (99 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (257 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (319 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (167 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (82 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (139 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (849 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (13 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (159 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (25 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (53 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (81 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (177 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (118 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (201 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (246 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (193 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (77 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (979 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (637 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1944800000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 125, 13 / 500, 69 / 2000, 173 / 4000, 53 / 1000, 51 / 800, 303 / 4000, 177 / 2000, 411 / 4000, 19 / 160, 137 / 1000, 317 / 2000],
        ds := [3419 / 100000000, 9897 / 10000000, 14619 / 10000000, 4873 / 2500000, 129947 / 50000000, 173263 / 50000000, 92407 / 20000000, 616047 / 100000000, 205349 / 25000000, 219039 / 20000000, 73013 / 5000000, 973507 / 50000000, 2596019 / 100000000],
        B' := 127989 / 200,
        cert := { m := 1279, r := 89 / 100, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (59 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (57 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (63 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (493 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (293 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (213 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (593 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (31 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (483 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (58 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (609 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (93 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (13) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (169 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (211 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (127 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (123 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (431 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (329 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (917 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (47 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (303 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (663 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (116) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (69 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (89 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (973 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 3), .pdd (209 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (92 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (296 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 15417000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 53 / 1000, 51 / 800, 303 / 4000, 177 / 2000, 411 / 4000, 19 / 160, 137 / 1000, 317 / 2000],
        ds := [1531 / 5000000, 4593 / 5000000, 3647 / 2500000, 19451 / 10000000, 5187 / 2000000, 34581 / 10000000, 46109 / 10000000, 61479 / 10000000, 20493 / 2500000, 109297 / 10000000, 14573 / 1000000, 194307 / 10000000, 259077 / 10000000],
        B' := 124217 / 200,
        cert := { m := 1242, r := 17 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (199 / 200) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((1, 16), .pdd (11 / 10) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((1, 17), .pdd (121 / 100) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 12), .pdd (51 / 25) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 13), .pdd (9 / 4) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 14), .pdd (51 / 20) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i8_r4_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w59_16 chain_18_P_i8_r4 = true := by
  decide +kernel

def chain_18_P_i8_r5 : WIntervalChainRat := {
  r := 5,
  X := 55663200 / 10159,
  Dcell := 4295,
  W_lo := 25 / 8,
  W_hi := 59 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 30429 / 40,
    cert := { m := 1521, r := 9 / 20, t := 6 }
  },
  steps := [
    {
      lamPrev := 5195100000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 13 / 400, 41 / 1000, 51 / 1000, 127 / 2000, 8 / 125, 161 / 2000, 161 / 2000, 51 / 500],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 1569343 / 100000000],
        B' := 144373 / 200,
        cert := { m := 1443, r := 73 / 100, t := 6 }
      },
      closures := [
        ((3, 14), .pdd (991 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (57 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (83 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (231 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (147 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (229 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (333 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (53 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (519 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (109 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (689 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (921 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (787 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (867 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (71 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (173 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (5 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (409 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (997 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (377 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (427 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 69237000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 41 / 2000, 33 / 1000, 43 / 1000, 53 / 1000, 51 / 800, 303 / 4000, 177 / 2000, 411 / 4000, 13 / 125, 129 / 1000],
        ds := [3419 / 100000000, 28977 / 100000000, 58091 / 50000000, 15491 / 10000000, 206547 / 100000000, 275397 / 100000000, 367197 / 100000000, 489597 / 100000000, 652797 / 100000000, 870397 / 100000000, 116053 / 10000000, 2329767 / 100000000],
        B' := 13337 / 20,
        cert := { m := 1333, r := 7 / 10, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (29 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (943 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (81 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (199 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (39 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (13 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (223 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (311 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (87 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (581 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (101 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (193 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (16 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (481 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (168 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (941 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (103 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (197 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (327 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (983 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (137 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (83 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (98 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (15 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (25 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (187 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (453 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (151 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (357 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (137 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (227 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (77 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (513 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (116 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (102 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (321 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (153 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (231 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 153330000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 53 / 1000, 51 / 800, 303 / 4000, 177 / 2000, 411 / 4000, 19 / 160, 137 / 1000],
        ds := [1439 / 10000000, 1351 / 1250000, 459 / 312500, 153 / 78125, 204 / 78125, 272 / 78125, 23211 / 5000000, 7737 / 1250000, 2579 / 312500, 55019 / 5000000, 73359 / 5000000, 313 / 16000],
        B' := 12493 / 20,
        cert := { m := 1249, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (969 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (54 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (151 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (183 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (108 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (529 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (641 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (188 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (91 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (49 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (25 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (151 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (177 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (107 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((11, 4), .pdd (499 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (115) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (202) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (302) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (366 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (169) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (296) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1410100000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 53 / 1000, 51 / 800, 303 / 4000, 177 / 2000, 411 / 4000, 19 / 160, 137 / 1000],
        ds := [1531 / 5000000, 4593 / 5000000, 459 / 312500, 153 / 78125, 204 / 78125, 272 / 78125, 23211 / 5000000, 7737 / 1250000, 2579 / 312500, 55019 / 5000000, 73359 / 5000000, 313 / 16000],
        B' := 15483 / 25,
        cert := { m := 1238, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (561 / 1000) { m := 1249, r := 0, t := 1 } 625 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i8_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w59_16 chain_18_P_i8_r5 = true := by
  decide +kernel

def chain_18_P_i8_r6 : WIntervalChainRat := {
  r := 6,
  X := 394227000 / 2419,
  Dcell := 73005,
  W_lo := 25 / 8,
  W_hi := 59 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000],
    B' := 18779 / 25,
    cert := { m := 1502, r := 8 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 1025500000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 29 / 2000, 1 / 40, 33 / 1000, 17 / 400, 51 / 1000, 127 / 2000, 157 / 2000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 68757 / 100000000, 128769 / 100000000, 171693 / 100000000, 57231 / 25000000, 19077 / 6250000, 6359 / 1562500, 108527 / 20000000, 361757 / 50000000, 489951 / 50000000],
        B' := 137887 / 200,
        cert := { m := 1378, r := 87 / 100, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (187 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (467 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (337 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (119 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (899 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (301 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (487 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (73 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (199 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (379 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (167 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (343 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (107 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (64 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (146 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (111 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (701 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (16) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (191 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1077600000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 13 / 500, 69 / 2000, 173 / 4000, 53 / 1000, 51 / 800, 303 / 4000, 177 / 2000, 411 / 4000, 19 / 160],
        ds := [3599 / 100000000, 27997 / 25000000, 149491 / 100000000, 99661 / 50000000, 265763 / 100000000, 354351 / 100000000, 118117 / 25000000, 314979 / 50000000, 167989 / 20000000, 1119927 / 100000000, 1493237 / 100000000],
        B' := 126101 / 200,
        cert := { m := 1261, r := 1 / 100, t := 2 }
      },
      closures := [
        ((1, 17), .pdd (191 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (42 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (217 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (16 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (23 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (319 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (106 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (27 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (166 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (77 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (543 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (188 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (999 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (127 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (543 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (421 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (119 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (82 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (109 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (139 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (111 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (86 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (121 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (67 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (223 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (59 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (211 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (327 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (461 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (639 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (957 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (43 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (192 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (298 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (839 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (163 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (183 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (327 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (101) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (77 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (129 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (58) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (104) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1544100000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 53 / 1000, 51 / 800, 303 / 4000, 177 / 2000, 411 / 4000, 19 / 160],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 19911 / 10000000, 26549 / 10000000, 35399 / 10000000, 47199 / 10000000, 62933 / 10000000, 83911 / 10000000, 55941 / 5000000, 18647 / 1250000],
        B' := 61319 / 100,
        cert := { m := 1226, r := 19 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (821 / 1000) { m := 1261, r := 0, t := 1 } 631 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (38 / 25) { m := 1261, r := 0, t := 1 } 631 0 0 1),
        ((2, 13), .pdd (179 / 100) { m := 1261, r := 0, t := 1 } 631 0 0 1),
        ((2, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i8_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w59_16 chain_18_P_i8_r6 = true := by
  decide +kernel

def chain_18_P_i8_r7 : WIntervalChainRat := {
  r := 7,
  X := 20105512200 / 4763,
  Dcell := 1241081,
  W_lo := 25 / 8,
  W_hi := 59 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000],
    B' := 73613 / 100,
    cert := { m := 1472, r := 13 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 126710000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 7 / 1000, 7 / 400, 57 / 2000, 41 / 1000, 51 / 1000, 51 / 800, 73 / 1000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 88557 / 50000000, 236153 / 100000000, 314871 / 100000000, 104957 / 25000000, 559771 / 100000000, 373181 / 50000000, 19903 / 2000000],
        B' := 130127 / 200,
        cert := { m := 1301, r := 27 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (197 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (207 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (459 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (88 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (109 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (91 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (277 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (79 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (134 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (98 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (299 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (117 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (221 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (369 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (113 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (859 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (227 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (99 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (467 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (207 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (829 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (321 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (212 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 9486600000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 53 / 1000, 51 / 800, 303 / 4000, 177 / 2000, 411 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 3697 / 2500000, 20293 / 10000000, 13529 / 5000000, 18039 / 5000000, 6013 / 1250000, 64139 / 10000000, 85519 / 10000000, 57013 / 5000000],
        B' := 120687 / 200,
        cert := { m := 1206, r := 87 / 100, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (141 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (63 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (87 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (327 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (186 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (208 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (117 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (14) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (163 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (221 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (138 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (33) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (383 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (218 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (189 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (483 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (301 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (72) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (837 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (476 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (114) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (147) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (188) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (234) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (280) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (145) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (207) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (267) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (342) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (426) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (246) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (351) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (455) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (582) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i8_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w59_16 chain_18_P_i8_r7 = true := by
  decide +kernel

def chain_18_P_i8_r8 : WIntervalChainRat := {
  r := 8,
  X := 3520359144000 / 25009,
  Dcell := 27163265,
  W_lo := 25 / 8,
  W_hi := 59 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000],
    B' := 35973 / 50,
    cert := { m := 1438, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 13046000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 11 / 1000, 23 / 1000, 69 / 2000, 173 / 4000, 53 / 1000, 51 / 800, 303 / 4000, 177 / 2000],
        ds := [3419 / 100000000, 1799 / 4000000, 4949 / 3125000, 105579 / 50000000, 56309 / 20000000, 187697 / 50000000, 250263 / 50000000, 83421 / 12500000, 35593 / 4000000],
        B' := 61813 / 100,
        cert := { m := 1236, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (929 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (163 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 9), .pdd (23 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (71 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (89 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (223 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (127 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (217 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (167 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (479 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (647 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (839 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (277 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (237 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (731 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (21 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (141 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (71 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (113 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (967 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (149 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (107 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (109 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (271 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (92 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (142 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (117 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (397 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (493 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (98 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (67 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i8_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w59_16 chain_18_P_i8_r8 = true := by
  decide +kernel

def chain_18_P_i8_r9 : WIntervalChainRat := {
  r := 9,
  X := 9974350821600 / 2977,
  Dcell := 461775501,
  W_lo := 25 / 8,
  W_hi := 59 / 16,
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
        Rs := [7 / 2000, 17 / 1000, 13 / 500, 69 / 2000, 173 / 4000, 53 / 1000, 51 / 800, 303 / 4000],
        ds := [4899 / 100000000, 3459 / 3125000, 76933 / 50000000, 41031 / 20000000, 13677 / 5000000, 375337 / 100000000, 250987 / 50000000, 669533 / 100000000],
        B' := 29677 / 50,
        cert := { m := 1187, r := 2 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (481 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (28 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (39 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (179 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (127 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (177 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (233 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (147 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (719 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (397 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (299 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (417 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (11) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (257 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (867 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (131 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (91 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (24) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (303 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (21 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (177 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (267 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (186 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (49) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (337 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (254 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (709 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i8_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w59_16 chain_18_P_i8_r9 = true := by
  decide +kernel

def chain_18_P_i8_r10 : WIntervalChainRat := {
  r := 10,
  X := 26353107483200 / 133,
  Dcell := 16470692177,
  W_lo := 25 / 8,
  W_hi := 59 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000],
    B' := 27089 / 40,
    cert := { m := 1354, r := 9 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 51484000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 53 / 1000, 51 / 800],
        ds := [2249 / 10000000, 9999 / 10000000, 3697 / 2500000, 819 / 400000, 27301 / 10000000, 37533 / 10000000, 50197 / 10000000],
        B' := 114559 / 200,
        cert := { m := 1145, r := 59 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (961 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (59 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (7 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (58 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (261 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (463 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (537 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (311 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (198 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (97 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (73 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (187 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (114 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (271 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (81 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (237 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (32) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (204 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (499 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (593 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (166 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (97 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (653 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (833 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (102) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i8_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w59_16 chain_18_P_i8_r10 = true := by
  decide +kernel

def chain_18_P_i8_r11 : WIntervalChainRat := {
  r := 11,
  X := 1480545920489745600 / 2357,
  Dcell := 34271896307633,
  W_lo := 25 / 8,
  W_hi := 59 / 16,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000],
    B' := 6907 / 10,
    cert := { m := 1381, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 151050000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 53 / 1000],
        ds := [1209 / 10000000, 5519 / 5000000, 3697 / 2500000, 819 / 400000, 27301 / 10000000, 37533 / 10000000],
        B' := 120479 / 200,
        cert := { m := 1204, r := 79 / 100, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (479 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (131 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (31 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (103 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (283 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (477 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (421 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (279 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (7) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (991 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (131 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (83 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (101 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (983 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (153 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (217 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (287 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (363 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (221 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i8_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w59_16 chain_18_P_i8_r11 = true := by
  decide +kernel

def caps_18_w19_4_pairs : List (ℕ × ℕ) :=
  [(7, 800), (7, 400), (13, 500), (69, 2000), (173, 4000), (21, 400), (251, 4000), (37, 500), (347, 4000), (403, 4000), (233, 2000), (537, 4000), (311, 2000), (181, 1000), (171, 800), (259, 1000), (0, 1)]
def caps_18_w19_4 : List ℚ := ratCapsToList caps_18_w19_4_pairs
theorem caps_18_w19_4_ok : checkRatCapsNatDyadic 18 2048 19 4 caps_18_w19_4_pairs = true := by
  decide +kernel

def chain_18_P_i9_r4 : WIntervalChainRat := {
  r := 4,
  X := 6557760 / 65233,
  Dcell := 253,
  W_lo := 59 / 16,
  W_hi := 19 / 4,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133, 13 / 114],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000, 389029 / 20000000],
    B' := 3801 / 5,
    cert := { m := 1520, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 15733000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 21 / 2000, 21 / 1000, 29 / 1000, 41 / 1000, 51 / 1000, 23 / 400, 127 / 2000, 161 / 2000, 161 / 2000, 23 / 250, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 28761 / 100000000, 90411 / 100000000, 30137 / 25000000, 160731 / 100000000, 53577 / 25000000, 57149 / 20000000, 190497 / 50000000, 507993 / 100000000, 27093 / 4000000, 9031 / 1000000, 907909 / 50000000],
        B' := 73481 / 100,
        cert := { m := 1469, r := 31 / 50, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (39 / 40) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (229 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (11 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (157 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (949 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (49 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (351 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (283 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (893 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (117 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (837 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (107 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (271 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (871 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (3) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (761 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (263 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (181 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (817 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (23 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 936370000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 200, 27 / 1000, 73 / 2000, 101 / 2000, 121 / 2000, 127 / 2000, 161 / 2000, 83 / 1000, 13 / 125, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 2333 / 3125000, 20333 / 20000000, 67777 / 50000000, 180739 / 100000000, 120493 / 50000000, 64263 / 20000000, 21421 / 5000000, 571227 / 100000000, 761637 / 100000000, 253879 / 25000000, 677011 / 50000000],
        B' := 17984 / 25,
        cert := { m := 1438, r := 18 / 25, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (493 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (37 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (919 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (149 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (309 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (104 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (113 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (67 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (199 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (111 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (877 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (281 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (209 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (241 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (521 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (951 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (129 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (779 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (823 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (104 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (431 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 168300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 7 / 1000, 7 / 400, 63 / 2000, 41 / 1000, 51 / 1000, 251 / 4000, 37 / 500, 83 / 1000, 403 / 4000, 13 / 125, 59 / 500, 279 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 73691 / 50000000, 19651 / 10000000, 131007 / 50000000, 349353 / 100000000, 93161 / 20000000, 310537 / 50000000, 828099 / 100000000, 276033 / 25000000, 92011 / 6250000, 1107139 / 50000000],
        B' := 135843 / 200,
        cert := { m := 1358, r := 43 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (117 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (917 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (13 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (209 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (74 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (99 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (257 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (319 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (341 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (289 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (441 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (25 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (17 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (667 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (113 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (173 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (177 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (118 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (123 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (43 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (21 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (207 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (77 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (979 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (637 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1944800000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 125, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 251 / 4000, 37 / 500, 347 / 4000, 403 / 4000, 233 / 2000, 537 / 4000, 311 / 2000],
        ds := [3419 / 100000000, 9897 / 10000000, 35163 / 25000000, 11721 / 6250000, 3907 / 1562500, 166699 / 50000000, 444531 / 100000000, 592709 / 100000000, 790279 / 100000000, 526853 / 50000000, 702471 / 50000000, 234157 / 12500000, 99907 / 4000000],
        B' := 1279 / 2,
        cert := { m := 1279, r := 0, t := 1 }
      },
      closures := [
        ((2, 13), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (59 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (57 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (63 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (493 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (293 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (213 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (593 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (31 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (483 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (58 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (621 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (949 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (66 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (173 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (43 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (259 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (261 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (459 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (701 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (977 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (101 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (163 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (713 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (15) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (242 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (106) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 3), .pdd (57 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (129 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 23576000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 251 / 4000, 37 / 500, 347 / 4000, 403 / 4000, 233 / 2000, 537 / 4000, 311 / 2000],
        ds := [1531 / 5000000, 4593 / 5000000, 7017 / 5000000, 18713 / 10000000, 24951 / 10000000, 8317 / 2500000, 22179 / 5000000, 11829 / 2000000, 78861 / 10000000, 26287 / 2500000, 70099 / 5000000, 186931 / 10000000, 124621 / 5000000],
        B' := 124131 / 200,
        cert := { m := 1241, r := 31 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (441 / 500) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((1, 16), .pdd (197 / 200) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((1, 17), .pdd (109 / 100) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 12), .pdd (44 / 25) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 13), .pdd (49 / 25) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 14), .pdd (56 / 25) { m := 1279, r := 0, t := 1 } 640 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i9_r4_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w19_4 chain_18_P_i9_r4 = true := by
  decide +kernel

def chain_18_P_i9_r5 : WIntervalChainRat := {
  r := 5,
  X := 111326400 / 32633,
  Dcell := 4295,
  W_lo := 59 / 16,
  W_hi := 19 / 4,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 151293 / 200,
    cert := { m := 1512, r := 93 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 5195100000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 13 / 400, 41 / 1000, 51 / 1000, 127 / 2000, 8 / 125, 161 / 2000, 161 / 2000, 51 / 500],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 1569343 / 100000000],
        B' := 3588 / 5,
        cert := { m := 1435, r := 1 / 5, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (991 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (57 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (83 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (231 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (147 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (229 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (333 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (53 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (519 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (109 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (689 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (921 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (787 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (867 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (71 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (173 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (5 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (409 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (997 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (377 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (427 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 69237000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 41 / 2000, 33 / 1000, 43 / 1000, 21 / 400, 251 / 4000, 37 / 500, 347 / 4000, 403 / 4000, 13 / 125, 129 / 1000],
        ds := [3419 / 100000000, 28977 / 100000000, 58091 / 50000000, 15491 / 10000000, 206547 / 100000000, 275397 / 100000000, 367197 / 100000000, 489597 / 100000000, 652797 / 100000000, 870397 / 100000000, 116053 / 10000000, 2329767 / 100000000],
        B' := 132517 / 200,
        cert := { m := 1325, r := 17 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (29 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (943 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (81 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (199 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (39 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (13 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (223 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (311 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (87 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (581 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (197 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (327 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (491 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (343 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (107 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (34 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (143 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (177 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (419 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (801 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (133 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (193 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (321 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (38 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (29 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (241 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (549 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (13) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (249 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (102 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (321 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (153 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (231 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 153330000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 251 / 4000, 37 / 500, 347 / 4000, 403 / 4000, 233 / 2000, 537 / 4000],
        ds := [1439 / 10000000, 10573 / 10000000, 7049 / 5000000, 9399 / 5000000, 5013 / 2000000, 1671 / 500000, 44561 / 10000000, 11883 / 2000000, 3961 / 500000, 105627 / 10000000, 140837 / 10000000, 187783 / 10000000],
        B' := 62427 / 100,
        cert := { m := 1248, r := 27 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (969 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (54 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (151 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (183 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (108 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (529 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (641 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (188 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (91 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (49 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (25 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (151 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (177 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (107 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((11, 4), .pdd (537 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (124) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (217) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (325) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (797 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (184) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (322) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 2170400000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 251 / 4000, 37 / 500, 347 / 4000, 403 / 4000, 233 / 2000, 537 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 7047 / 5000000, 2349 / 1250000, 783 / 312500, 33409 / 10000000, 22273 / 5000000, 11879 / 2000000, 39597 / 5000000, 13199 / 1250000, 14079 / 1000000, 187721 / 10000000],
        B' := 123753 / 200,
        cert := { m := 1237, r := 53 / 100, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (499 / 1000) { m := 1248, r := 0, t := 1 } 625 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i9_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w19_4 chain_18_P_i9_r5 = true := by
  decide +kernel

def chain_18_P_i9_r6 : WIntervalChainRat := {
  r := 6,
  X := 394227000 / 3401,
  Dcell := 73005,
  W_lo := 59 / 16,
  W_hi := 19 / 4,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000],
    B' := 149619 / 200,
    cert := { m := 1496, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1025500000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 29 / 2000, 1 / 40, 33 / 1000, 17 / 400, 51 / 1000, 127 / 2000, 157 / 2000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 68757 / 100000000, 128769 / 100000000, 171693 / 100000000, 57231 / 25000000, 19077 / 6250000, 6359 / 1562500, 108527 / 20000000, 361757 / 50000000, 489951 / 50000000],
        B' := 68637 / 100,
        cert := { m := 1372, r := 37 / 50, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (187 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (467 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (337 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (119 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (899 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (301 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (487 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (73 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (199 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (379 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (167 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (343 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (107 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (64 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (146 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (111 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (701 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (16) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (191 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1077600000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 251 / 4000, 37 / 500, 347 / 4000, 403 / 4000, 233 / 2000],
        ds := [3599 / 100000000, 843 / 781250, 143873 / 100000000, 191831 / 100000000, 10231 / 4000000, 170517 / 50000000, 56839 / 12500000, 606283 / 100000000, 404189 / 50000000, 538919 / 50000000, 718559 / 50000000],
        B' := 5047 / 8,
        cert := { m := 1261, r := 3 / 4, t := 6 }
      },
      closures := [
        ((1, 17), .pdd (191 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (42 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (217 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (16 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (23 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (319 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (106 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (27 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (166 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (77 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (543 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (188 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (999 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (127 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (277 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (859 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (84 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (223 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (283 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (179 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (126 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (349 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (232 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (63 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (45 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (349 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (246 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (341 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (229 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (409 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (317 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (447 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (87 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (196 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (70) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (109) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (829 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (139 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (312 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (112) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 2262100000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 251 / 4000, 37 / 500, 347 / 4000, 403 / 4000, 233 / 2000],
        ds := [1531 / 5000000, 4593 / 5000000, 14357 / 10000000, 19143 / 10000000, 6381 / 2500000, 2127 / 625000, 709 / 156250, 30251 / 5000000, 8067 / 1000000, 107561 / 10000000, 28683 / 2000000],
        B' := 24529 / 40,
        cert := { m := 1226, r := 9 / 20, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (389 / 500) { m := 1261, r := 0, t := 1 } 631 0 0 1),
        ((1, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (71 / 50) { m := 1261, r := 0, t := 1 } 631 0 0 1),
        ((2, 13), .pdd (169 / 100) { m := 1261, r := 0, t := 1 } 631 0 0 1),
        ((2, 14), .pdd (39 / 20) { m := 1261, r := 0, t := 1 } 631 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i9_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w19_4 chain_18_P_i9_r6 = true := by
  decide +kernel

def chain_18_P_i9_r7 : WIntervalChainRat := {
  r := 7,
  X := 160844097600 / 46009,
  Dcell := 1241081,
  W_lo := 59 / 16,
  W_hi := 19 / 4,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000],
    B' := 146887 / 200,
    cert := { m := 1468, r := 87 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 126710000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 7 / 1000, 7 / 400, 57 / 2000, 41 / 1000, 51 / 1000, 251 / 4000, 73 / 1000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 88557 / 50000000, 236153 / 100000000, 314871 / 100000000, 104957 / 25000000, 559771 / 100000000, 373181 / 50000000, 19903 / 2000000],
        B' := 129787 / 200,
        cert := { m := 1297, r := 87 / 100, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (197 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (207 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (459 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (88 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (109 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (91 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (277 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (79 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (134 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (98 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (299 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (28 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (61 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (23 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (767 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (117 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (859 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (227 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (99 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (467 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (207 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (829 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (321 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (212 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 9486600000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 251 / 4000, 37 / 500, 347 / 4000, 403 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 73 / 50000, 19467 / 10000000, 6489 / 2500000, 34609 / 10000000, 23073 / 5000000, 7691 / 1250000, 41019 / 5000000, 13673 / 1250000],
        B' := 60447 / 100,
        cert := { m := 1208, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (141 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (63 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (87 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (327 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (186 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (208 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (117 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (14) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (163 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (221 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (138 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (33) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (383 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (218 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (77 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (493 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (307 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (147 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (427 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (971 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (121) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (157) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (201) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (299) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (154) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (220) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (285) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (364) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (454) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (263) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (376) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (487) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (623) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i9_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w19_4 chain_18_P_i9_r7 = true := by
  decide +kernel

def chain_18_P_i9_r8 : WIntervalChainRat := {
  r := 8,
  X := 586726524000 / 5033,
  Dcell := 27163265,
  W_lo := 59 / 16,
  W_hi := 19 / 4,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000],
    B' := 17944 / 25,
    cert := { m := 1435, r := 13 / 25, t := 8 }
  },
  steps := [
    {
      lamPrev := 13046000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 11 / 1000, 23 / 1000, 69 / 2000, 173 / 4000, 21 / 400, 251 / 4000, 37 / 500, 347 / 4000],
        ds := [3419 / 100000000, 1799 / 4000000, 15207 / 10000000, 202761 / 100000000, 67587 / 25000000, 22529 / 6250000, 480619 / 100000000, 320413 / 50000000, 170887 / 20000000],
        B' := 61899 / 100,
        cert := { m := 1237, r := 49 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (929 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (163 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 9), .pdd (23 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (71 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (89 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (223 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (127 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (217 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (167 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (479 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (647 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (839 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (71 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (141 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (483 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (149 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (72 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (74 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (587 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (101 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (31 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (111 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (233 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (289 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (197 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (303 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (423 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (21 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (104 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (357 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i9_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w19_4 chain_18_P_i9_r8 = true := by
  decide +kernel

def chain_18_P_i9_r9 : WIntervalChainRat := {
  r := 9,
  X := 2992305246480 / 991,
  Dcell := 461775501,
  W_lo := 59 / 16,
  W_hi := 19 / 4,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000],
    B' := 139021 / 200,
    cert := { m := 1390, r := 21 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 690600000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 17 / 1000, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 251 / 4000, 37 / 500],
        ds := [4899 / 100000000, 3459 / 3125000, 37431 / 25000000, 199633 / 100000000, 133089 / 50000000, 44363 / 12500000, 236603 / 50000000, 315471 / 50000000],
        B' := 59491 / 100,
        cert := { m := 1189, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 17), .pdd (481 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (28 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (39 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (179 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (127 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (177 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (233 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (147 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (719 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (397 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (299 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (417 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (11) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (131 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (221 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (133 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (93 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (49 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (309 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (92 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (277 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (387 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (509 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (213 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (36) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (543 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (757 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i9_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w19_4 chain_18_P_i9_r9 = true := by
  decide +kernel

def chain_18_P_i9_r10 : WIntervalChainRat := {
  r := 10,
  X := 44470868877900 / 271,
  Dcell := 16470692177,
  W_lo := 59 / 16,
  W_hi := 19 / 4,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000],
    B' := 67553 / 100,
    cert := { m := 1351, r := 3 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 51484000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 251 / 4000],
        ds := [2249 / 10000000, 9999 / 10000000, 3697 / 2500000, 10063 / 5000000, 5367 / 2000000, 1789 / 500000, 47707 / 10000000],
        B' := 114459 / 200,
        cert := { m := 1144, r := 59 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (961 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (59 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (7 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (58 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (261 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (463 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (537 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (311 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (198 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (97 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (73 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (187 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (114 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (271 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (83 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (121 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (163 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (208 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (509 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (121 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (69 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (252 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (679 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (433 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (106) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i9_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w19_4 chain_18_P_i9_r10 = true := by
  decide +kernel

def chain_18_P_i9_r11 : WIntervalChainRat := {
  r := 11,
  X := 740272960244872800 / 1423,
  Dcell := 34271896307633,
  W_lo := 59 / 16,
  W_hi := 19 / 4,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000],
    B' := 137801 / 200,
    cert := { m := 1378, r := 1 / 100, t := 2 }
  },
  steps := [
    {
      lamPrev := 151050000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400],
        ds := [1209 / 10000000, 5519 / 5000000, 3697 / 2500000, 10119 / 5000000, 3373 / 1250000, 35979 / 10000000],
        B' := 60129 / 100,
        cert := { m := 1202, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (479 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (131 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (31 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (103 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (283 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (477 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (421 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (279 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (7) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (991 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (131 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (83 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (101 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (221 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (293 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (37) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (451 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i9_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w19_4 chain_18_P_i9_r11 = true := by
  decide +kernel

def chain_18_P_i10_r4 : WIntervalChainRat := {
  r := 4,
  X := 1092960 / 25073,
  Dcell := 253,
  W_lo := 19 / 4,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133, 13 / 114],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000, 389029 / 20000000],
    B' := 18817 / 25,
    cert := { m := 1505, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 15733000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 21 / 2000, 21 / 1000, 29 / 1000, 41 / 1000, 51 / 1000, 23 / 400, 127 / 2000, 161 / 2000, 161 / 2000, 23 / 250, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 28761 / 100000000, 90411 / 100000000, 30137 / 25000000, 160731 / 100000000, 53577 / 25000000, 57149 / 20000000, 190497 / 50000000, 507993 / 100000000, 27093 / 4000000, 9031 / 1000000, 907909 / 50000000],
        B' := 72729 / 100,
        cert := { m := 1454, r := 29 / 50, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (39 / 40) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (229 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (11 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (157 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (949 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (49 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (351 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (283 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (893 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (117 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (837 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (107 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (271 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (56 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (871 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (3) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (761 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (263 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (181 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (817 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (23 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 936370000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 3 / 200, 27 / 1000, 73 / 2000, 101 / 2000, 121 / 2000, 127 / 2000, 161 / 2000, 83 / 1000, 13 / 125, 13 / 125, 13 / 114],
        ds := [3419 / 100000000, 2383 / 20000000, 2333 / 3125000, 20333 / 20000000, 67777 / 50000000, 180739 / 100000000, 120493 / 50000000, 64263 / 20000000, 21421 / 5000000, 571227 / 100000000, 761637 / 100000000, 253879 / 25000000, 677011 / 50000000],
        B' := 17796 / 25,
        cert := { m := 1423, r := 17 / 25, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (493 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (37 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (919 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (149 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (309 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (104 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (113 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (67 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (199 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (111 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (877 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (281 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (209 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (241 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (521 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (951 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (129 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (779 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (823 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (104 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (431 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (12) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 168300000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 7 / 1000, 7 / 400, 63 / 2000, 41 / 1000, 51 / 1000, 1 / 16, 147 / 2000, 83 / 1000, 393 / 4000, 13 / 125, 59 / 500, 279 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 73691 / 50000000, 19651 / 10000000, 131007 / 50000000, 349353 / 100000000, 93161 / 20000000, 310537 / 50000000, 828099 / 100000000, 276033 / 25000000, 92011 / 6250000, 1107139 / 50000000],
        B' := 134339 / 200,
        cert := { m := 1343, r := 39 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (117 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (917 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (13 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (113 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (209 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (74 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (99 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (257 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (87 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (59 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (319 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (7 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (583 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (891 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (63 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (141 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (34 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (88 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (177 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (118 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (67 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (47 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (113 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (77 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (35 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (979 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (637 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1944800000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 125, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 453 / 4000, 521 / 4000, 301 / 2000],
        ds := [3419 / 100000000, 19749 / 20000000, 6583 / 5000000, 175547 / 100000000, 234063 / 100000000, 78021 / 25000000, 416113 / 100000000, 277409 / 50000000, 369879 / 50000000, 123293 / 12500000, 657563 / 50000000, 876751 / 50000000, 2338003 / 100000000],
        B' := 127709 / 200,
        cert := { m := 1277, r := 9 / 100, t := 2 }
      },
      closures := [
        ((2, 13), .pdd (951 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (34 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (33 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (59 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (57 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (63 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (493 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (293 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (213 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (593 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (31 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (483 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (58 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (621 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (949 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (66 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (173 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (43 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (259 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (63 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (138 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (97 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (741 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (103) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (113 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (182 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (159 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (140) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (171 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (55) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (120) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 3), .pdd (66 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 4), .pdd (116 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((13, 5), .pdd (749 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 48872000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 453 / 4000, 521 / 4000, 301 / 2000],
        ds := [1531 / 5000000, 4593 / 5000000, 2627 / 2000000, 8757 / 5000000, 2919 / 1250000, 973 / 312500, 8303 / 2000000, 27677 / 5000000, 36903 / 5000000, 98409 / 10000000, 131213 / 10000000, 174951 / 10000000, 233269 / 10000000],
        B' := 61969 / 100,
        cert := { m := 1239, r := 19 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (177 / 250) { m := 1277, r := 0, t := 1 } 639 1 4 10),
        ((1, 16), .pdd (401 / 500) { m := 1277, r := 0, t := 1 } 639 0 0 1),
        ((1, 17), .pdd (899 / 1000) { m := 1277, r := 0, t := 1 } 639 0 0 1),
        ((2, 12), .pdd (133 / 100) { m := 1277, r := 0, t := 1 } 639 0 0 1),
        ((2, 13), .pdd (38 / 25) { m := 1277, r := 0, t := 1 } 639 0 0 1),
        ((2, 14), .pdd (177 / 100) { m := 1277, r := 0, t := 1 } 639 0 0 1),
        ((2, 15), .pdd (203 / 100) { m := 1277, r := 0, t := 1 } 639 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i10_r4_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i10_r4 = true := by
  decide +kernel

def chain_18_P_i10_r5 : WIntervalChainRat := {
  r := 5,
  X := 111326400 / 75257,
  Dcell := 4295,
  W_lo := 19 / 4,
  W_hi := 9,
  initRow := {
    Rs := [1 / 342, 2 / 323, 3 / 304, 4 / 285, 5 / 266, 6 / 247, 7 / 228, 8 / 209, 9 / 190, 10 / 171, 11 / 152, 12 / 133],
    ds := [3419 / 100000000, 2383 / 20000000, 4723 / 20000000, 7967 / 20000000, 62531 / 100000000, 9469 / 10000000, 70497 / 50000000, 209007 / 100000000, 19463 / 6250000, 117597 / 25000000, 36343 / 5000000, 1161269 / 100000000],
    B' := 149789 / 200,
    cert := { m := 1497, r := 89 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 5195100000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 2 / 323, 13 / 1000, 43 / 2000, 13 / 400, 41 / 1000, 51 / 1000, 127 / 2000, 8 / 125, 161 / 2000, 161 / 2000, 51 / 500],
        ds := [3419 / 100000000, 2383 / 20000000, 26129 / 50000000, 46803 / 50000000, 124809 / 100000000, 166413 / 100000000, 55471 / 25000000, 147923 / 50000000, 197231 / 50000000, 10519 / 2000000, 701267 / 100000000, 1569343 / 100000000],
        B' := 17752 / 25,
        cert := { m := 1420, r := 4 / 25, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (991 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (33 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (57 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (83 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (231 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (233 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (147 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (229 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (333 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (53 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (519 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (109 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (689 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (921 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (9 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (787 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (867 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (71 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (173 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (5 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (409 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (997 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (377 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (123 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (102 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (427 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 69237000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 342, 9 / 1000, 41 / 2000, 33 / 1000, 43 / 1000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 13 / 125, 129 / 1000],
        ds := [3419 / 100000000, 28977 / 100000000, 58091 / 50000000, 15491 / 10000000, 206547 / 100000000, 275397 / 100000000, 367197 / 100000000, 489597 / 100000000, 652797 / 100000000, 870397 / 100000000, 116053 / 10000000, 2329767 / 100000000],
        B' := 131013 / 200,
        cert := { m := 1310, r := 13 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (953 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (29 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (943 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (81 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (199 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (39 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (13 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (67 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (223 / 250) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (37 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (111 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (311 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (87 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (581 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (197 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (327 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (491 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (343 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (48 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (54 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (207 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (687 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (103 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (72 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (9 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (427 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (817 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (102 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (51 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (339 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (803 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (51 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (9 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (6) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (71 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (136 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (102 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (68 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (321 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (153 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (231 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (77 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 153330000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 453 / 4000, 521 / 4000],
        ds := [1439 / 10000000, 9951 / 10000000, 13269 / 10000000, 17693 / 10000000, 23591 / 10000000, 6291 / 2000000, 2097 / 500000, 699 / 125000, 233 / 31250, 49707 / 5000000, 132553 / 10000000, 88369 / 5000000],
        B' := 2491 / 4,
        cert := { m := 1245, r := 1 / 2, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (969 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (27 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (54 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (151 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (183 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (108 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (529 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (641 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (188 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (91 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (49 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (25 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (151 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (177 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (107 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((11, 4), .pdd (299 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (138) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (242) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (362) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 4), .pdd (181 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 5), .pdd (209) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((12, 6), .pdd (366) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 4227600000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 453 / 4000, 521 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 3313 / 2500000, 1767 / 1000000, 589 / 250000, 15707 / 5000000, 20943 / 5000000, 6981 / 1250000, 14893 / 2000000, 99287 / 10000000, 132383 / 10000000, 176511 / 10000000],
        B' := 61679 / 100,
        cert := { m := 1233, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (39 / 100) { m := 1245, r := 0, t := 1 } 623 0 0 1),
        ((1, 16), .pdd (23 / 50) { m := 1245, r := 0, t := 1 } 623 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i10_r5_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i10_r5 = true := by
  decide +kernel

def chain_18_P_i10_r6 : WIntervalChainRat := {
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
        Rs := [1 / 342, 2 / 323, 29 / 2000, 1 / 40, 33 / 1000, 17 / 400, 51 / 1000, 127 / 2000, 157 / 2000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 2383 / 20000000, 68757 / 100000000, 128769 / 100000000, 171693 / 100000000, 57231 / 25000000, 19077 / 6250000, 6359 / 1562500, 108527 / 20000000, 361757 / 50000000, 489951 / 50000000],
        B' := 13577 / 20,
        cert := { m := 1357, r := 7 / 10, t := 6 }
      },
      closures := [
        ((3, 13), .pdd (187 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (467 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (99 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (139 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (9 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (337 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (119 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (899 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (301 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (487 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (73 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (199 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (379 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (167 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (79 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (18 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (343 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (107 / 125) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (64 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (146 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (111 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (701 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (16) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (827 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (191 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (57 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 1077600000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 1000, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 453 / 4000],
        ds := [3599 / 100000000, 25491 / 25000000, 8497 / 6250000, 18127 / 10000000, 120847 / 50000000, 322259 / 100000000, 429679 / 100000000, 286453 / 50000000, 6111 / 800000, 2037 / 200000, 1358001 / 100000000],
        B' := 12569 / 20,
        cert := { m := 1256, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 17), .pdd (191 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (103 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (29 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (42 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (171 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (217 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (267 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (16 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (23 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (319 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (106 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (27 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (166 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (77 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (543 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (188 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (999 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (127 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (277 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (859 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (121 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (84 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (223 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (283 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (58 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (18) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (127 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (176 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (234 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (129 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (23) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (178 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (251 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (139 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (54 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (121 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (216 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (67) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (472 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (19) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (214 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (382 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (118) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 4), .pdd (231 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 5), .pdd (31) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 6), .pdd (348 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((11, 7), .pdd (124) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 3985100000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000, 453 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 3387 / 2500000, 3613 / 2000000, 24087 / 10000000, 8029 / 2500000, 21411 / 5000000, 7137 / 1250000, 76129 / 10000000, 50753 / 5000000, 67671 / 5000000],
        B' := 122079 / 200,
        cert := { m := 1220, r := 79 / 100, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (583 / 1000) { m := 1256, r := 0, t := 1 } 629 0 0 1),
        ((1, 16), .pdd (669 / 1000) { m := 1256, r := 0, t := 1 } 629 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (99 / 100) { m := 1256, r := 0, t := 1 } 629 0 0 1),
        ((2, 13), .pdd (121 / 100) { m := 1256, r := 0, t := 1 } 629 0 0 1),
        ((2, 14), .pdd (143 / 100) { m := 1256, r := 0, t := 1 } 629 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_18_P_i10_r6_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i10_r6 = true := by
  decide +kernel

def chain_18_P_i10_r7 : WIntervalChainRat := {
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
        Rs := [1 / 342, 7 / 1000, 7 / 400, 57 / 2000, 41 / 1000, 51 / 1000, 1 / 16, 73 / 1000, 161 / 2000, 189 / 2000],
        ds := [3419 / 100000000, 8089 / 50000000, 102889 / 100000000, 88557 / 50000000, 236153 / 100000000, 314871 / 100000000, 104957 / 25000000, 559771 / 100000000, 373181 / 50000000, 19903 / 2000000],
        B' := 64249 / 100,
        cert := { m := 1284, r := 49 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (197 / 200) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (121 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (931 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (41 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (207 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (459 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (7 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (271 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (88 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (109 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (91 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (277 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (79 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (134 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (31 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (47 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (98 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (299 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (853 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (113 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (123 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (116 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (31 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (59 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (859 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (227 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (99 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (467 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (19 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (501 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (207 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (829 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (321 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (212 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (37 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    },
    {
      lamPrev := 9486600000000000000000000000000000,
      nextRow := {
        Rs := [7 / 800, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000, 393 / 4000],
        ds := [1531 / 5000000, 4593 / 5000000, 6931 / 5000000, 18483 / 10000000, 4929 / 2000000, 1643 / 500000, 21907 / 5000000, 58419 / 10000000, 19473 / 2500000, 6491 / 625000],
        B' := 15044 / 25,
        cert := { m := 1203, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (32 / 25) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (7 / 5) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 12), .pdd (269 / 100) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (303 / 100) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (67 / 20) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (623 / 100) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (711 / 100) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (799 / 100) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (11) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (133 / 10) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (31 / 2) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (177 / 10) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (103 / 5) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (259 / 10) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (156 / 5) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (73 / 2) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (417 / 10) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (71 / 2) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (46) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (289 / 5) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (348 / 5) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (813 / 10) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (929 / 10) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (112) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (147) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (191) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (240) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (289) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (144) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (211) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (277) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (359) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (451) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((10, 5), .pdd (255) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((10, 6), .pdd (373) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((10, 7), .pdd (491) { m := 1284, r := 0, t := 1 } 643 0 0 1),
        ((10, 8), .pdd (635) { m := 1284, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i10_r7_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i10_r7 = true := by
  decide +kernel

def chain_18_P_i10_r8 : WIntervalChainRat := {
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
        Rs := [1 / 342, 11 / 1000, 23 / 1000, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000, 341 / 4000],
        ds := [3419 / 100000000, 1799 / 4000000, 36693 / 25000000, 12231 / 6250000, 4077 / 1562500, 1359 / 390625, 463873 / 100000000, 309249 / 50000000, 103083 / 12500000],
        B' := 30861 / 50,
        cert := { m := 1234, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (47 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (23 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (137 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (929 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (63 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (163 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .pdd (249 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 9), .pdd (23 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (71 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (11 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (89 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .pdd (223 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 8), .pdd (127 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (217 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (167 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (479 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (647 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .pdd (839 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 7), .pdd (71 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (141 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (483 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (149 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (107 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (72 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (299 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (593 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (157 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (112 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (119 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (589 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (117 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (309 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 5), .pdd (131 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 6), .pdd (447 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 7), .pdd (111 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 8), .pdd (22) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((9, 9), .pdd (377 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i10_r8_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i10_r8 = true := by
  decide +kernel

def chain_18_P_i10_r9 : WIntervalChainRat := {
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
        Rs := [7 / 2000, 17 / 1000, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16, 147 / 2000],
        ds := [4899 / 100000000, 3459 / 3125000, 29519 / 20000000, 98397 / 50000000, 262393 / 100000000, 174929 / 50000000, 233239 / 50000000, 621971 / 100000000],
        B' := 118629 / 200,
        cert := { m := 1186, r := 29 / 100, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (481 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (28 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (133 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (39 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .pdd (179 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 11), .pdd (187 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (237 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (289 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (86 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (127 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (177 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (233 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (147 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (719 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (397 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (299 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (417 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (11) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (139 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (131 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (221 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (133 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (93 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (49 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (309 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (11) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (93 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (28) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (391 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (257 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 6), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 7), .pdd (217 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 8), .pdd (367 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 9), .pdd (553 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((8, 10), .pdd (771 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i10_r9_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i10_r9 = true := by
  decide +kernel

def chain_18_P_i10_r10 : WIntervalChainRat := {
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
        Rs := [3 / 400, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400, 1 / 16],
        ds := [2249 / 10000000, 9999 / 10000000, 3697 / 2500000, 4983 / 2500000, 26577 / 10000000, 8859 / 2500000, 47249 / 10000000],
        B' := 114021 / 200,
        cert := { m := 1140, r := 21 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (961 / 1000) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 16), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (59 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (7 / 4) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (51 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (58 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (261 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (39 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (463 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (537 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (311 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (198 / 25) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (97 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (23 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (109 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (73 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (187 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (114 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (271 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (83 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (121 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (163 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (208 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (509 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (121 / 2) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 7), .pdd (174 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 8), .pdd (509 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 9), .pdd (343 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 10), .pdd (437 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((7, 11), .pdd (107) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i10_r10_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i10_r10 = true := by
  decide +kernel

def chain_18_P_i10_r11 : WIntervalChainRat := {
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
        Rs := [11 / 2000, 7 / 400, 13 / 500, 69 / 2000, 173 / 4000, 21 / 400],
        ds := [1209 / 10000000, 5519 / 5000000, 3697 / 2500000, 10119 / 5000000, 3373 / 1250000, 35979 / 10000000],
        B' := 2395 / 4,
        cert := { m := 1197, r := 1 / 2, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (479 / 500) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((1, 17), .pdd (107 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 12), .pdd (131 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 13), .pdd (31 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 14), .pdd (181 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 15), .pdd (103 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((2, 16), .dmax { m := 1245, r := 0, t := 1 }),
        ((3, 11), .pdd (283 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 12), .pdd (173 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 13), .pdd (41 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 14), .pdd (477 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((3, 15), .dmax { m := 1245, r := 0, t := 1 }),
        ((4, 9), .pdd (421 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 10), .pdd (279 / 50) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 11), .pdd (141 / 20) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 12), .pdd (859 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 13), .pdd (51 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((4, 14), .dmax { m := 1245, r := 0, t := 1 }),
        ((5, 8), .pdd (7) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 9), .pdd (991 / 100) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 10), .pdd (131 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 11), .pdd (83 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 12), .pdd (101 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((5, 13), .dmax { m := 1245, r := 0, t := 1 }),
        ((6, 7), .pdd (10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 8), .pdd (78 / 5) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 9), .pdd (221 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 10), .pdd (293 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 11), .pdd (37) { m := 1286, r := 0, t := 1 } 643 0 0 1),
        ((6, 12), .pdd (451 / 10) { m := 1286, r := 0, t := 1 } 643 0 0 1)
      ]
    }
  ]
}

theorem chain_18_P_i10_r11_ok :
    checkWIntervalChainRat 18 (GcdShiftGen.dmaxTable 18) StagedCells.sharpM_18 NQ_eighteen_W_P facsBase18
      B_tgt_eighteen_W_P (some B_mid3_eighteen_W_P) caps_18_w9_1 chain_18_P_i10_r11 = true := by
  decide +kernel

private def Wlo_18_P (iv : Fin 11) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | 1 => 25 / 16
  | 2 => 29 / 16
  | 3 => 33 / 16
  | 4 => 37 / 16
  | 5 => 39 / 16
  | 6 => 21 / 8
  | 7 => 23 / 8
  | 8 => 25 / 8
  | 9 => 59 / 16
  | _ => 19 / 4

private def Whi_18_P (iv : Fin 11) : ℚ :=
  match iv.1 with
  | 0 => 25 / 16
  | 1 => 29 / 16
  | 2 => 33 / 16
  | 3 => 37 / 16
  | 4 => 39 / 16
  | 5 => 21 / 8
  | 6 => 23 / 8
  | 7 => 25 / 8
  | 8 => 59 / 16
  | 9 => 19 / 4
  | _ => 9

private def capsOf_18_P (iv : Fin 11) : List ℚ :=
  match iv.1 with
  | 0 => caps_18_w25_16
  | 1 => caps_18_w29_16
  | 2 => caps_18_w33_16
  | 3 => caps_18_w37_16
  | 4 => caps_18_w39_16
  | 5 => caps_18_w21_8
  | 6 => caps_18_w23_8
  | 7 => caps_18_w25_8
  | 8 => caps_18_w59_16
  | 9 => caps_18_w19_4
  | _ => caps_18_w9_1

private def chainOf_18_P (iv : Fin 11) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | 0, 0 => chain_18_P_i0_r4
  | 0, 1 => chain_18_P_i0_r5
  | 0, 2 => chain_18_P_i0_r6
  | 0, 3 => chain_18_P_i0_r7
  | 0, 4 => chain_18_P_i0_r8
  | 0, 5 => chain_18_P_i0_r9
  | 0, 6 => chain_18_P_i0_r10
  | 0, _ => chain_18_P_i0_r11
  | 1, 0 => chain_18_P_i1_r4
  | 1, 1 => chain_18_P_i1_r5
  | 1, 2 => chain_18_P_i1_r6
  | 1, 3 => chain_18_P_i1_r7
  | 1, 4 => chain_18_P_i1_r8
  | 1, 5 => chain_18_P_i1_r9
  | 1, 6 => chain_18_P_i1_r10
  | 1, _ => chain_18_P_i1_r11
  | 2, 0 => chain_18_P_i2_r4
  | 2, 1 => chain_18_P_i2_r5
  | 2, 2 => chain_18_P_i2_r6
  | 2, 3 => chain_18_P_i2_r7
  | 2, 4 => chain_18_P_i2_r8
  | 2, 5 => chain_18_P_i2_r9
  | 2, 6 => chain_18_P_i2_r10
  | 2, _ => chain_18_P_i2_r11
  | 3, 0 => chain_18_P_i3_r4
  | 3, 1 => chain_18_P_i3_r5
  | 3, 2 => chain_18_P_i3_r6
  | 3, 3 => chain_18_P_i3_r7
  | 3, 4 => chain_18_P_i3_r8
  | 3, 5 => chain_18_P_i3_r9
  | 3, 6 => chain_18_P_i3_r10
  | 3, _ => chain_18_P_i3_r11
  | 4, 0 => chain_18_P_i4_r4
  | 4, 1 => chain_18_P_i4_r5
  | 4, 2 => chain_18_P_i4_r6
  | 4, 3 => chain_18_P_i4_r7
  | 4, 4 => chain_18_P_i4_r8
  | 4, 5 => chain_18_P_i4_r9
  | 4, 6 => chain_18_P_i4_r10
  | 4, _ => chain_18_P_i4_r11
  | 5, 0 => chain_18_P_i5_r4
  | 5, 1 => chain_18_P_i5_r5
  | 5, 2 => chain_18_P_i5_r6
  | 5, 3 => chain_18_P_i5_r7
  | 5, 4 => chain_18_P_i5_r8
  | 5, 5 => chain_18_P_i5_r9
  | 5, 6 => chain_18_P_i5_r10
  | 5, _ => chain_18_P_i5_r11
  | 6, 0 => chain_18_P_i6_r4
  | 6, 1 => chain_18_P_i6_r5
  | 6, 2 => chain_18_P_i6_r6
  | 6, 3 => chain_18_P_i6_r7
  | 6, 4 => chain_18_P_i6_r8
  | 6, 5 => chain_18_P_i6_r9
  | 6, 6 => chain_18_P_i6_r10
  | 6, _ => chain_18_P_i6_r11
  | 7, 0 => chain_18_P_i7_r4
  | 7, 1 => chain_18_P_i7_r5
  | 7, 2 => chain_18_P_i7_r6
  | 7, 3 => chain_18_P_i7_r7
  | 7, 4 => chain_18_P_i7_r8
  | 7, 5 => chain_18_P_i7_r9
  | 7, 6 => chain_18_P_i7_r10
  | 7, _ => chain_18_P_i7_r11
  | 8, 0 => chain_18_P_i8_r4
  | 8, 1 => chain_18_P_i8_r5
  | 8, 2 => chain_18_P_i8_r6
  | 8, 3 => chain_18_P_i8_r7
  | 8, 4 => chain_18_P_i8_r8
  | 8, 5 => chain_18_P_i8_r9
  | 8, 6 => chain_18_P_i8_r10
  | 8, _ => chain_18_P_i8_r11
  | 9, 0 => chain_18_P_i9_r4
  | 9, 1 => chain_18_P_i9_r5
  | 9, 2 => chain_18_P_i9_r6
  | 9, 3 => chain_18_P_i9_r7
  | 9, 4 => chain_18_P_i9_r8
  | 9, 5 => chain_18_P_i9_r9
  | 9, 6 => chain_18_P_i9_r10
  | 9, _ => chain_18_P_i9_r11
  | _, 0 => chain_18_P_i10_r4
  | _, 1 => chain_18_P_i10_r5
  | _, 2 => chain_18_P_i10_r6
  | _, 3 => chain_18_P_i10_r7
  | _, 4 => chain_18_P_i10_r8
  | _, 5 => chain_18_P_i10_r9
  | _, 6 => chain_18_P_i10_r10
  | _, _ => chain_18_P_i10_r11

private def ivList_18_P : List (Fin 11) := List.finRange 11

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = 18` (`k = 19`):**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_eighteen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 18, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_eighteen_W_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_eighteen_W_P primes_eighteen_W_P
    623 0 0 1 modulus_eighteen_W_P primes_eighteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_eighteen_W_P.toFinset, q) = NQ_eighteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_eighteen_W_P_eq.symm)
  have hlog_ge : (B_tgt_eighteen_W_P : ℝ) ≤ Real.log ((232792560 * NQ_eighteen_W_P : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 18 → ℕ, IsCounterexample v → IsPrimitive v →
      232792560 * NQ_eighteen_W_P ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_18_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 18) (M := 2048)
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
    by_cases h0 : w ≤ (25 / 16 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_18_P], by norm_num [Wlo_18_P]; linarith, by norm_num [Whi_18_P]; linarith⟩
    · push Not at h0
      by_cases h1 : w ≤ (29 / 16 : ℝ)
      · exact ⟨⟨1, by omega⟩, by simp [ivList_18_P], by norm_num [Wlo_18_P]; linarith, by norm_num [Whi_18_P]; linarith⟩
      · push Not at h1
        by_cases h2 : w ≤ (33 / 16 : ℝ)
        · exact ⟨⟨2, by omega⟩, by simp [ivList_18_P], by norm_num [Wlo_18_P]; linarith, by norm_num [Whi_18_P]; linarith⟩
        · push Not at h2
          by_cases h3 : w ≤ (37 / 16 : ℝ)
          · exact ⟨⟨3, by omega⟩, by simp [ivList_18_P], by norm_num [Wlo_18_P]; linarith, by norm_num [Whi_18_P]; linarith⟩
          · push Not at h3
            by_cases h4 : w ≤ (39 / 16 : ℝ)
            · exact ⟨⟨4, by omega⟩, by simp [ivList_18_P], by norm_num [Wlo_18_P]; linarith, by norm_num [Whi_18_P]; linarith⟩
            · push Not at h4
              by_cases h5 : w ≤ (21 / 8 : ℝ)
              · exact ⟨⟨5, by omega⟩, by simp [ivList_18_P], by norm_num [Wlo_18_P]; linarith, by norm_num [Whi_18_P]; linarith⟩
              · push Not at h5
                by_cases h6 : w ≤ (23 / 8 : ℝ)
                · exact ⟨⟨6, by omega⟩, by simp [ivList_18_P], by norm_num [Wlo_18_P]; linarith, by norm_num [Whi_18_P]; linarith⟩
                · push Not at h6
                  by_cases h7 : w ≤ (25 / 8 : ℝ)
                  · exact ⟨⟨7, by omega⟩, by simp [ivList_18_P], by norm_num [Wlo_18_P]; linarith, by norm_num [Whi_18_P]; linarith⟩
                  · push Not at h7
                    by_cases h8 : w ≤ (59 / 16 : ℝ)
                    · exact ⟨⟨8, by omega⟩, by simp [ivList_18_P], by norm_num [Wlo_18_P]; linarith, by norm_num [Whi_18_P]; linarith⟩
                    · push Not at h8
                      by_cases h9 : w ≤ (19 / 4 : ℝ)
                      · exact ⟨⟨9, by omega⟩, by simp [ivList_18_P], by norm_num [Wlo_18_P]; linarith, by norm_num [Whi_18_P]; linarith⟩
                      · push Not at h9
                        exact ⟨⟨10, by omega⟩, by simp [ivList_18_P], by norm_num [Wlo_18_P]; linarith, by norm_num [Whi_18_P]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk <;> interval_cases ck <;> exact ⟨rfl, rfl⟩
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
          interval_cases ivk <;> exact hrow
        · have hrow : scCap18 5 a ≤ 4295 := scCap18_P_rowCap_5 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap18 6 a ≤ 73005 := scCap18_P_rowCap_6 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap18 7 a ≤ 1241081 := scCap18_P_rowCap_7 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap18 8 a ≤ 27163265 := scCap18_P_rowCap_8 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap18 9 a ≤ 461775501 := scCap18_P_rowCap_9 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap18 10 a ≤ 16470692177 := scCap18_P_rowCap_10 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap18 11 a ≤ 34271896307633 := scCap18_P_rowCap_11 a hra ha_le
          interval_cases ivk <;> exact hrow
      have hr_eq : (chainOf_18_P iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> interval_cases ivk <;> rfl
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
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      have hDc_eq : (chainOf_18_P iv ⟨7, by omega⟩).Dcell = 34271896307633 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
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
    · interval_cases ck
      · rw [show chainOf_18_P ⟨1, hiv⟩ ⟨0, hck⟩ = chain_18_P_i1_r4 from rfl]; dsimp only [chain_18_P_i1_r4]
        exact MultiRankShapeCert.schurW (by omega) (31191 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r4_w25_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨1, hiv⟩ ⟨1, hck⟩ = chain_18_P_i1_r5 from rfl]; dsimp only [chain_18_P_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (4627 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨1, hiv⟩ ⟨2, hck⟩ = chain_18_P_i1_r6 from rfl]; dsimp only [chain_18_P_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (3671 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨1, hiv⟩ ⟨3, hck⟩ = chain_18_P_i1_r7 from rfl]; dsimp only [chain_18_P_i1_r7]
        exact MultiRankShapeCert.schurW (by omega) (290) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨1, hiv⟩ ⟨4, hck⟩ = chain_18_P_i1_r8 from rfl]; dsimp only [chain_18_P_i1_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨1, hiv⟩ ⟨5, hck⟩ = chain_18_P_i1_r9 from rfl]; dsimp only [chain_18_P_i1_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨1, hiv⟩ ⟨6, hck⟩ = chain_18_P_i1_r10 from rfl]; dsimp only [chain_18_P_i1_r10]
        exact MultiRankShapeCert.schurW (by omega) (2493 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r10_w25_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨1, hiv⟩ ⟨7, hck⟩ = chain_18_P_i1_r11 from rfl]; dsimp only [chain_18_P_i1_r11]
        exact MultiRankShapeCert.schurW (by omega) (3273 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r11_w25_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_18_P ⟨2, hiv⟩ ⟨0, hck⟩ = chain_18_P_i2_r4 from rfl]; dsimp only [chain_18_P_i2_r4]
        exact MultiRankShapeCert.schurW (by omega) (73151 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r4_w29_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨2, hiv⟩ ⟨1, hck⟩ = chain_18_P_i2_r5 from rfl]; dsimp only [chain_18_P_i2_r5]
        exact MultiRankShapeCert.schurW (by omega) (48011 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r5_w29_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨2, hiv⟩ ⟨2, hck⟩ = chain_18_P_i2_r6 from rfl]; dsimp only [chain_18_P_i2_r6]
        exact MultiRankShapeCert.schurW (by omega) (3671 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨2, hiv⟩ ⟨3, hck⟩ = chain_18_P_i2_r7 from rfl]; dsimp only [chain_18_P_i2_r7]
        exact MultiRankShapeCert.schurW (by omega) (290) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨2, hiv⟩ ⟨4, hck⟩ = chain_18_P_i2_r8 from rfl]; dsimp only [chain_18_P_i2_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨2, hiv⟩ ⟨5, hck⟩ = chain_18_P_i2_r9 from rfl]; dsimp only [chain_18_P_i2_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨2, hiv⟩ ⟨6, hck⟩ = chain_18_P_i2_r10 from rfl]; dsimp only [chain_18_P_i2_r10]
        exact MultiRankShapeCert.schurW (by omega) (5847 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r10_w29_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨2, hiv⟩ ⟨7, hck⟩ = chain_18_P_i2_r11 from rfl]; dsimp only [chain_18_P_i2_r11]
        exact MultiRankShapeCert.schurW (by omega) (1919 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r11_w29_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_18_P ⟨3, hiv⟩ ⟨0, hck⟩ = chain_18_P_i3_r4 from rfl]; dsimp only [chain_18_P_i3_r4]
        exact MultiRankShapeCert.schurW (by omega) (21077 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r4_w33_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨3, hiv⟩ ⟨1, hck⟩ = chain_18_P_i3_r5 from rfl]; dsimp only [chain_18_P_i3_r5]
        exact MultiRankShapeCert.schurW (by omega) (11067 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r5_w33_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨3, hiv⟩ ⟨2, hck⟩ = chain_18_P_i3_r6 from rfl]; dsimp only [chain_18_P_i3_r6]
        exact MultiRankShapeCert.schurW (by omega) (3671 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨3, hiv⟩ ⟨3, hck⟩ = chain_18_P_i3_r7 from rfl]; dsimp only [chain_18_P_i3_r7]
        exact MultiRankShapeCert.schurW (by omega) (290) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨3, hiv⟩ ⟨4, hck⟩ = chain_18_P_i3_r8 from rfl]; dsimp only [chain_18_P_i3_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨3, hiv⟩ ⟨5, hck⟩ = chain_18_P_i3_r9 from rfl]; dsimp only [chain_18_P_i3_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨3, hiv⟩ ⟨6, hck⟩ = chain_18_P_i3_r10 from rfl]; dsimp only [chain_18_P_i3_r10]
        exact MultiRankShapeCert.schurW (by omega) (6739 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r10_w33_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨3, hiv⟩ ⟨7, hck⟩ = chain_18_P_i3_r11 from rfl]; dsimp only [chain_18_P_i3_r11]
        exact MultiRankShapeCert.schurW (by omega) (4423 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r11_w33_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_18_P ⟨4, hiv⟩ ⟨0, hck⟩ = chain_18_P_i4_r4 from rfl]; dsimp only [chain_18_P_i4_r4]
        exact MultiRankShapeCert.directW (by omega) (24066 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r4_w37_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨4, hiv⟩ ⟨1, hck⟩ = chain_18_P_i4_r5 from rfl]; dsimp only [chain_18_P_i4_r5]
        exact MultiRankShapeCert.schurW (by omega) (31437 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r5_w37_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨4, hiv⟩ ⟨2, hck⟩ = chain_18_P_i4_r6 from rfl]; dsimp only [chain_18_P_i4_r6]
        exact MultiRankShapeCert.schurW (by omega) (20633 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r6_w37_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨4, hiv⟩ ⟨3, hck⟩ = chain_18_P_i4_r7 from rfl]; dsimp only [chain_18_P_i4_r7]
        exact MultiRankShapeCert.schurW (by omega) (290) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨4, hiv⟩ ⟨4, hck⟩ = chain_18_P_i4_r8 from rfl]; dsimp only [chain_18_P_i4_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨4, hiv⟩ ⟨5, hck⟩ = chain_18_P_i4_r9 from rfl]; dsimp only [chain_18_P_i4_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨4, hiv⟩ ⟨6, hck⟩ = chain_18_P_i4_r10 from rfl]; dsimp only [chain_18_P_i4_r10]
        exact MultiRankShapeCert.schurW (by omega) (3829 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r10_w37_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨4, hiv⟩ ⟨7, hck⟩ = chain_18_P_i4_r11 from rfl]; dsimp only [chain_18_P_i4_r11]
        exact MultiRankShapeCert.schurW (by omega) (2513 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r11_w37_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_18_P ⟨5, hiv⟩ ⟨0, hck⟩ = chain_18_P_i5_r4 from rfl]; dsimp only [chain_18_P_i5_r4]
        exact MultiRankShapeCert.directW (by omega) (21733 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r4_w39_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨5, hiv⟩ ⟨1, hck⟩ = chain_18_P_i5_r5 from rfl]; dsimp only [chain_18_P_i5_r5]
        exact MultiRankShapeCert.schurW (by omega) (66711 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r5_w39_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨5, hiv⟩ ⟨2, hck⟩ = chain_18_P_i5_r6 from rfl]; dsimp only [chain_18_P_i5_r6]
        exact MultiRankShapeCert.schurW (by omega) (8757 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r6_w39_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨5, hiv⟩ ⟨3, hck⟩ = chain_18_P_i5_r7 from rfl]; dsimp only [chain_18_P_i5_r7]
        exact MultiRankShapeCert.schurW (by omega) (290) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨5, hiv⟩ ⟨4, hck⟩ = chain_18_P_i5_r8 from rfl]; dsimp only [chain_18_P_i5_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨5, hiv⟩ ⟨5, hck⟩ = chain_18_P_i5_r9 from rfl]; dsimp only [chain_18_P_i5_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨5, hiv⟩ ⟨6, hck⟩ = chain_18_P_i5_r10 from rfl]; dsimp only [chain_18_P_i5_r10]
        exact MultiRankShapeCert.schurW (by omega) (325 / 4) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r10_w39_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨5, hiv⟩ ⟨7, hck⟩ = chain_18_P_i5_r11 from rfl]; dsimp only [chain_18_P_i5_r11]
        exact MultiRankShapeCert.schurW (by omega) (5333 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r11_w39_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_18_P ⟨6, hiv⟩ ⟨0, hck⟩ = chain_18_P_i6_r4 from rfl]; dsimp only [chain_18_P_i6_r4]
        exact MultiRankShapeCert.directW (by omega) (12969 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r4_w21_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨6, hiv⟩ ⟨1, hck⟩ = chain_18_P_i6_r5 from rfl]; dsimp only [chain_18_P_i6_r5]
        exact MultiRankShapeCert.schurW (by omega) (72539 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r5_w21_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨6, hiv⟩ ⟨2, hck⟩ = chain_18_P_i6_r6 from rfl]; dsimp only [chain_18_P_i6_r6]
        exact MultiRankShapeCert.schurW (by omega) (4761 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r6_w21_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨6, hiv⟩ ⟨3, hck⟩ = chain_18_P_i6_r7 from rfl]; dsimp only [chain_18_P_i6_r7]
        exact MultiRankShapeCert.schurW (by omega) (7812 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r7_w21_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨6, hiv⟩ ⟨4, hck⟩ = chain_18_P_i6_r8 from rfl]; dsimp only [chain_18_P_i6_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨6, hiv⟩ ⟨5, hck⟩ = chain_18_P_i6_r9 from rfl]; dsimp only [chain_18_P_i6_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨6, hiv⟩ ⟨6, hck⟩ = chain_18_P_i6_r10 from rfl]; dsimp only [chain_18_P_i6_r10]
        exact MultiRankShapeCert.schurW (by omega) (1767 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r10_w21_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨6, hiv⟩ ⟨7, hck⟩ = chain_18_P_i6_r11 from rfl]; dsimp only [chain_18_P_i6_r11]
        exact MultiRankShapeCert.schurW (by omega) (2899 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r11_w21_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_18_P ⟨7, hiv⟩ ⟨0, hck⟩ = chain_18_P_i7_r4 from rfl]; dsimp only [chain_18_P_i7_r4]
        exact MultiRankShapeCert.directW (by omega) (1629) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r4_w23_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨7, hiv⟩ ⟨1, hck⟩ = chain_18_P_i7_r5 from rfl]; dsimp only [chain_18_P_i7_r5]
        exact MultiRankShapeCert.directW (by omega) (81493 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r5_w23_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨7, hiv⟩ ⟨2, hck⟩ = chain_18_P_i7_r6 from rfl]; dsimp only [chain_18_P_i7_r6]
        exact MultiRankShapeCert.schurW (by omega) (10559 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r6_w23_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨7, hiv⟩ ⟨3, hck⟩ = chain_18_P_i7_r7 from rfl]; dsimp only [chain_18_P_i7_r7]
        exact MultiRankShapeCert.schurW (by omega) (34651 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r7_w23_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨7, hiv⟩ ⟨4, hck⟩ = chain_18_P_i7_r8 from rfl]; dsimp only [chain_18_P_i7_r8]
        exact MultiRankShapeCert.schurW (by omega) (2281 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨7, hiv⟩ ⟨5, hck⟩ = chain_18_P_i7_r9 from rfl]; dsimp only [chain_18_P_i7_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨7, hiv⟩ ⟨6, hck⟩ = chain_18_P_i7_r10 from rfl]; dsimp only [chain_18_P_i7_r10]
        exact MultiRankShapeCert.schurW (by omega) (9797 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r10_w23_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨7, hiv⟩ ⟨7, hck⟩ = chain_18_P_i7_r11 from rfl]; dsimp only [chain_18_P_i7_r11]
        exact MultiRankShapeCert.schurW (by omega) (643 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r11_w23_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_18_P ⟨8, hiv⟩ ⟨0, hck⟩ = chain_18_P_i8_r4 from rfl]; dsimp only [chain_18_P_i8_r4]
        exact MultiRankShapeCert.directW (by omega) (8123 / 4) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r4_w25_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨8, hiv⟩ ⟨1, hck⟩ = chain_18_P_i8_r5 from rfl]; dsimp only [chain_18_P_i8_r5]
        exact MultiRankShapeCert.directW (by omega) (10159 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r5_w25_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨8, hiv⟩ ⟨2, hck⟩ = chain_18_P_i8_r6 from rfl]; dsimp only [chain_18_P_i8_r6]
        exact MultiRankShapeCert.schurW (by omega) (14514 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r6_w25_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨8, hiv⟩ ⟨3, hck⟩ = chain_18_P_i8_r7 from rfl]; dsimp only [chain_18_P_i8_r7]
        exact MultiRankShapeCert.schurW (by omega) (9526 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r7_w25_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨8, hiv⟩ ⟨4, hck⟩ = chain_18_P_i8_r8 from rfl]; dsimp only [chain_18_P_i8_r8]
        exact MultiRankShapeCert.schurW (by omega) (25009 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r8_w25_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨8, hiv⟩ ⟨5, hck⟩ = chain_18_P_i8_r9 from rfl]; dsimp only [chain_18_P_i8_r9]
        exact MultiRankShapeCert.schurW (by omega) (8931 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_eighteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨8, hiv⟩ ⟨6, hck⟩ = chain_18_P_i8_r10 from rfl]; dsimp only [chain_18_P_i8_r10]
        exact MultiRankShapeCert.schurW (by omega) (10773 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r10_w25_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨8, hiv⟩ ⟨7, hck⟩ = chain_18_P_i8_r11 from rfl]; dsimp only [chain_18_P_i8_r11]
        exact MultiRankShapeCert.schurW (by omega) (7071 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r11_w25_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_18_P ⟨9, hiv⟩ ⟨0, hck⟩ = chain_18_P_i9_r4 from rfl]; dsimp only [chain_18_P_i9_r4]
        exact MultiRankShapeCert.directW (by omega) (65233 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r4_w59_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨9, hiv⟩ ⟨1, hck⟩ = chain_18_P_i9_r5 from rfl]; dsimp only [chain_18_P_i9_r5]
        exact MultiRankShapeCert.directW (by omega) (32633 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r5_w59_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨9, hiv⟩ ⟨2, hck⟩ = chain_18_P_i9_r6 from rfl]; dsimp only [chain_18_P_i9_r6]
        exact MultiRankShapeCert.directW (by omega) (20406 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r6_w59_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨9, hiv⟩ ⟨3, hck⟩ = chain_18_P_i9_r7 from rfl]; dsimp only [chain_18_P_i9_r7]
        exact MultiRankShapeCert.schurW (by omega) (46009 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r7_w59_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨9, hiv⟩ ⟨4, hck⟩ = chain_18_P_i9_r8 from rfl]; dsimp only [chain_18_P_i9_r8]
        exact MultiRankShapeCert.schurW (by omega) (15099 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r8_w59_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨9, hiv⟩ ⟨5, hck⟩ = chain_18_P_i9_r9 from rfl]; dsimp only [chain_18_P_i9_r9]
        exact MultiRankShapeCert.schurW (by omega) (991 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r9_w59_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨9, hiv⟩ ⟨6, hck⟩ = chain_18_P_i9_r10 from rfl]; dsimp only [chain_18_P_i9_r10]
        exact MultiRankShapeCert.schurW (by omega) (3252 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r10_w59_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨9, hiv⟩ ⟨7, hck⟩ = chain_18_P_i9_r11 from rfl]; dsimp only [chain_18_P_i9_r11]
        exact MultiRankShapeCert.schurW (by omega) (4269 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r11_w59_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_18_P ⟨10, hiv⟩ ⟨0, hck⟩ = chain_18_P_i10_r4 from rfl]; dsimp only [chain_18_P_i10_r4]
        exact MultiRankShapeCert.directW (by omega) (75219 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r4_w19_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨10, hiv⟩ ⟨1, hck⟩ = chain_18_P_i10_r5 from rfl]; dsimp only [chain_18_P_i10_r5]
        exact MultiRankShapeCert.directW (by omega) (75257 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r5_w19_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨10, hiv⟩ ⟨2, hck⟩ = chain_18_P_i10_r6 from rfl]; dsimp only [chain_18_P_i10_r6]
        exact MultiRankShapeCert.directW (by omega) (37647 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r6_w19_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨10, hiv⟩ ⟨3, hck⟩ = chain_18_P_i10_r7 from rfl]; dsimp only [chain_18_P_i10_r7]
        exact MultiRankShapeCert.directW (by omega) (94167 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r7_w19_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨10, hiv⟩ ⟨4, hck⟩ = chain_18_P_i10_r8 from rfl]; dsimp only [chain_18_P_i10_r8]
        exact MultiRankShapeCert.directW (by omega) (47107 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_18_r8_w19_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨10, hiv⟩ ⟨5, hck⟩ = chain_18_P_i10_r9 from rfl]; dsimp only [chain_18_P_i10_r9]
        exact MultiRankShapeCert.schurW (by omega) (26279 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r9_w19_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨10, hiv⟩ ⟨6, hck⟩ = chain_18_P_i10_r10 from rfl]; dsimp only [chain_18_P_i10_r10]
        exact MultiRankShapeCert.schurW (by omega) (4312 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r10_w19_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_18_P ⟨10, hiv⟩ ⟨7, hck⟩ = chain_18_P_i10_r11 from rfl]; dsimp only [chain_18_P_i10_r11]
        exact MultiRankShapeCert.schurW (by omega) (566 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_18_r11_w19_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w25_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_P, caps_18_w25_16] using hRle) (by simpa [capsOf_18_P, caps_18_w25_16] using hcap_ne) s hs
      simpa [Whi_18_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w29_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_P, caps_18_w29_16] using hRle) (by simpa [capsOf_18_P, caps_18_w29_16] using hcap_ne) s hs
      simpa [Whi_18_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w33_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_P, caps_18_w33_16] using hRle) (by simpa [capsOf_18_P, caps_18_w33_16] using hcap_ne) s hs
      simpa [Whi_18_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w37_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_P, caps_18_w37_16] using hRle) (by simpa [capsOf_18_P, caps_18_w37_16] using hcap_ne) s hs
      simpa [Whi_18_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w39_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_P, caps_18_w39_16] using hRle) (by simpa [capsOf_18_P, caps_18_w39_16] using hcap_ne) s hs
      simpa [Whi_18_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w21_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_P, caps_18_w21_8] using hRle) (by simpa [capsOf_18_P, caps_18_w21_8] using hcap_ne) s hs
      simpa [Whi_18_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w23_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_P, caps_18_w23_8] using hRle) (by simpa [capsOf_18_P, caps_18_w23_8] using hcap_ne) s hs
      simpa [Whi_18_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w25_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_P, caps_18_w25_8] using hRle) (by simpa [capsOf_18_P, caps_18_w25_8] using hcap_ne) s hs
      simpa [Whi_18_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w59_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_P, caps_18_w59_16] using hRle) (by simpa [capsOf_18_P, caps_18_w59_16] using hcap_ne) s hs
      simpa [Whi_18_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w19_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_18_P, caps_18_w19_4] using hRle) (by simpa [capsOf_18_P, caps_18_w19_4] using hcap_ne) s hs
      simpa [Whi_18_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_18_w9_1_ok j hj1 hjle R hR0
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
    · interval_cases ck
      · exact chain_18_P_i1_r4_ok
      · exact chain_18_P_i1_r5_ok
      · exact chain_18_P_i1_r6_ok
      · exact chain_18_P_i1_r7_ok
      · exact chain_18_P_i1_r8_ok
      · exact chain_18_P_i1_r9_ok
      · exact chain_18_P_i1_r10_ok
      · exact chain_18_P_i1_r11_ok
    · interval_cases ck
      · exact chain_18_P_i2_r4_ok
      · exact chain_18_P_i2_r5_ok
      · exact chain_18_P_i2_r6_ok
      · exact chain_18_P_i2_r7_ok
      · exact chain_18_P_i2_r8_ok
      · exact chain_18_P_i2_r9_ok
      · exact chain_18_P_i2_r10_ok
      · exact chain_18_P_i2_r11_ok
    · interval_cases ck
      · exact chain_18_P_i3_r4_ok
      · exact chain_18_P_i3_r5_ok
      · exact chain_18_P_i3_r6_ok
      · exact chain_18_P_i3_r7_ok
      · exact chain_18_P_i3_r8_ok
      · exact chain_18_P_i3_r9_ok
      · exact chain_18_P_i3_r10_ok
      · exact chain_18_P_i3_r11_ok
    · interval_cases ck
      · exact chain_18_P_i4_r4_ok
      · exact chain_18_P_i4_r5_ok
      · exact chain_18_P_i4_r6_ok
      · exact chain_18_P_i4_r7_ok
      · exact chain_18_P_i4_r8_ok
      · exact chain_18_P_i4_r9_ok
      · exact chain_18_P_i4_r10_ok
      · exact chain_18_P_i4_r11_ok
    · interval_cases ck
      · exact chain_18_P_i5_r4_ok
      · exact chain_18_P_i5_r5_ok
      · exact chain_18_P_i5_r6_ok
      · exact chain_18_P_i5_r7_ok
      · exact chain_18_P_i5_r8_ok
      · exact chain_18_P_i5_r9_ok
      · exact chain_18_P_i5_r10_ok
      · exact chain_18_P_i5_r11_ok
    · interval_cases ck
      · exact chain_18_P_i6_r4_ok
      · exact chain_18_P_i6_r5_ok
      · exact chain_18_P_i6_r6_ok
      · exact chain_18_P_i6_r7_ok
      · exact chain_18_P_i6_r8_ok
      · exact chain_18_P_i6_r9_ok
      · exact chain_18_P_i6_r10_ok
      · exact chain_18_P_i6_r11_ok
    · interval_cases ck
      · exact chain_18_P_i7_r4_ok
      · exact chain_18_P_i7_r5_ok
      · exact chain_18_P_i7_r6_ok
      · exact chain_18_P_i7_r7_ok
      · exact chain_18_P_i7_r8_ok
      · exact chain_18_P_i7_r9_ok
      · exact chain_18_P_i7_r10_ok
      · exact chain_18_P_i7_r11_ok
    · interval_cases ck
      · exact chain_18_P_i8_r4_ok
      · exact chain_18_P_i8_r5_ok
      · exact chain_18_P_i8_r6_ok
      · exact chain_18_P_i8_r7_ok
      · exact chain_18_P_i8_r8_ok
      · exact chain_18_P_i8_r9_ok
      · exact chain_18_P_i8_r10_ok
      · exact chain_18_P_i8_r11_ok
    · interval_cases ck
      · exact chain_18_P_i9_r4_ok
      · exact chain_18_P_i9_r5_ok
      · exact chain_18_P_i9_r6_ok
      · exact chain_18_P_i9_r7_ok
      · exact chain_18_P_i9_r8_ok
      · exact chain_18_P_i9_r9_ok
      · exact chain_18_P_i9_r10_ok
      · exact chain_18_P_i9_r11_ok
    · interval_cases ck
      · exact chain_18_P_i10_r4_ok
      · exact chain_18_P_i10_r5_ok
      · exact chain_18_P_i10_r6_ok
      · exact chain_18_P_i10_r7_ok
      · exact chain_18_P_i10_r8_ok
      · exact chain_18_P_i10_r9_ok
      · exact chain_18_P_i10_r10_ok
      · exact chain_18_P_i10_r11_ok

end LonelyRunner.NineteenWCerts.TrackP
