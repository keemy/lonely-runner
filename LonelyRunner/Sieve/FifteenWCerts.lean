module

public import LonelyRunner.Sieve.FlagDispatch
public import LonelyRunner.Sieve.StagedCellsLow
public import LonelyRunner.Sieve.SchurShapeWCertsLow14
public import LonelyRunner.Sieve.RelationCapsLow
public import LonelyRunner.Sieve.GenumCapsLow
public import LonelyRunner.Sieve.RelationRankSchur
public import LonelyRunner.Sieve.ProductBoundExt

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 15` (`n = 14`) Certificates

Generated deterministically by `scripts/emit_multirank_w_certs.py`.
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 128,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 396.0000`
- **Track `P` (pure-kernel, zero `GenumCaps`):** `56` primes `[191..547]`, `ln(D · ∏ Q) = 339.5255 > B_tgt = 339.5000` across `2` `W`-intervals.
- **Track `G` (parameterized on `GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14`):** `55` primes `[191..541]`, `ln(D · ∏ Q) = 333.2211 > B_tgt = 333.2000` across `3` `W`-intervals.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.FifteenWCerts

open scoped BigOperators Matrix
open LonelyRunner.FlagDispatch
open LonelyRunner.WeightedRounding
open LonelyRunner.SchurShapeW
open LonelyRunner.SchurShapeWCertsLow
open LonelyRunner.RppWSlice
open LonelyRunner.RelationCaps
open LonelyRunner.RelationCapsLow
open LonelyRunner.GenumCaps
open LonelyRunner.GenumCapsLow

/-! ## §1  Base Parameters (`D = 360360`, `M_14`) and Profile Row Caps -/

def facsBase14 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]

theorem checkDvdFacs_14_ok : PddWaste.checkDvdFacs 360360 facsBase14 = true := by
  decide +kernel

private theorem checkDvdFacs_one_ok : PddWaste.checkDvdFacs 1 [] = true := by
  decide +kernel

private theorem baseLcm_14_dvd_ce (v : Fin 14 → ℕ) (hv : IsCounterexample v) :
    360360 ∣ speedProd v := by
  rw [← baseLcm_fourteen]
  exact WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv

private theorem sharpM_14_bound_staged : ∀ x : ℝ, 0 < x → x ≤ 1 →
    x ^ 2 / (Staged.speedWeight x) ^ 14 ≤ (StagedCellsLow.sharpM_14 : ℝ) := by
  intro x hx0 hx1
  simpa [Staged.speedWeight, WeightedRounding.speedWeight] using StagedCellsLow.sharpM_14_bound x hx0 hx1

private theorem scCap14_P_rowCap_3 : ∀ a, 4 ≤ a → a ≤ 14 → scCap14 3 a ≤ 45 := by
  decide +kernel
private theorem scCap14_P_rowCap_4 : ∀ a, 5 ≤ a → a ≤ 14 → scCap14 4 a ≤ 585 := by
  decide +kernel
private theorem scCap14_P_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 14 → scCap14 5 a ≤ 7605 := by
  decide +kernel
private theorem scCap14_P_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 14 → scCap14 6 a ≤ 98865 := by
  decide +kernel
private theorem scCap14_P_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 14 → scCap14 7 a ≤ 1285245 := by
  decide +kernel
private theorem scCap14_P_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 14 → scCap14 8 a ≤ 33046166 := by
  decide +kernel
private theorem scCap14_P_rowCap_9 : ∀ a, 10 ≤ a → a ≤ 14 → scCap14 9 a ≤ 10604499373 := by
  decide +kernel

/-- Unconditional `H₀ = 961` `r = 0` shape inequality for any `n = 14` counterexample,
reusing the exact Bernstein brackets of `ProductBoundExtHigh.lean` (`ellipsoid_speed_product_bound_fourteen`). -/
theorem h0_shape_fourteen_961 (v : Fin 14 → ℕ) (hv : IsCounterexample v)
    (k₀ : Fin 14) (hmax : ∀ k, v k ≤ v k₀) :
    let u : Fin 14 → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    let q : Fin 14 → ℝ := fun i => Staged.speedWeight (u i)
    ((961 : ℚ) : ℝ) * (∏ i : Fin 14, u i) ^ ((2 : ℝ) / (14 : ℝ)) ≤
      (∑ i : Fin 14, u i ^ 2 / q i) * (∏ i : Fin 14, q i) := by
  refine h0_shape_of_ellipsoid_certs (n := 14) (K := 8) (p₁ := 97) (p₂ := 4) (pm := 1)
    (Cm := 17489277510041964508320) (Cp := 311435653638956381476654015410674192105462334221693) (H₀ := 961)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hv.1 hv.2 k₀ hmax
  · -- Middle factor: `A = 111`, `B = 14`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 111) (B := 14) (r₁l := (16 / 203)) (r₁h := (19 / 241))
      (r₂l := (111 / 130)) (r₂h := (187 / 219)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (16 / 203 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (16 / 203 : ℝ) ^ 2 := by norm_num
        suffices h : (16 / 203 : ℝ) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (16 / 203 : ℝ) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) =
            -((14 : ℝ) * ((16 / 203 : ℝ) - x) ^2 +
              (2580 / 203 : ℝ) * ((16 / 203 : ℝ) - x) * x +
              (62 / 41209 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (14 : ℝ) * ((16 / 203 : ℝ) - x) ^2 +
              (2580 / 203 : ℝ) * ((16 / 203 : ℝ) - x) * x +
              (62 / 41209 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (19 / 241 : ℝ) := by linarith
        have hb : 0 ≤ (111 / 130 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((111 / 130 : ℝ) - (19 / 241 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((111 / 130 : ℝ) - (19 / 241 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((111 / 130 : ℝ) - (19 / 241 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) =
            (104 / 58081 : ℝ) * ((111 / 130 : ℝ) - x) ^2 +
              (391429 / 3133 : ℝ) * ((111 / 130 : ℝ) - x) * (x - (19 / 241 : ℝ)) +
              (1 / 325 : ℝ) * (x - (19 / 241 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (187 / 219 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (187 / 219 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (187 / 219 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (187 / 219 : ℝ)) ^ 2 *
            (-(2 * (111 : ℝ) - (14 : ℝ)) * x ^ 2 + 2 * ((111 : ℝ) - (14 : ℝ)) * x - (14 : ℝ)) =
            -((124 / 47961 : ℝ) * ((1 : ℝ) - x) ^2 +
              (1720 / 73 : ℝ) * ((1 : ℝ) - x) * (x - (187 / 219 : ℝ)) +
              (28 : ℝ) * (x - (187 / 219 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (124 / 47961 : ℝ) * ((1 : ℝ) - x) ^2 +
              (1720 / 73 : ℝ) * ((1 : ℝ) - x) * (x - (187 / 219 : ℝ)) +
              (28 : ℝ) * (x - (187 / 219 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 112`, `Ap = 108`, `Bp = 24`, `Cp = 208`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 14) (M := 112) (Ap := 108) (Bp := 24) (Cp := 208)
      (z₁l := (41 / 267)) (z₁h := (43 / 280)) (z₂l := (98 / 111)) (z₂h := (181 / 205))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (41 / 267 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (41 / 267 : ℝ) ^ 5 := by norm_num
        suffices h : (41 / 267 : ℝ) ^ 5 * pairDerivPoly 14 112 108 24 208 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (41 / 267 : ℝ) ^ 5 * pairDerivPoly 14 112 108 24 208 x =
            -((65856 : ℝ) * ((41 / 267 : ℝ) - x) ^5 +
              (22234240 / 89 : ℝ) * ((41 / 267 : ℝ) - x) ^4 * x +
              (25286944816 / 71289 : ℝ) * ((41 / 267 : ℝ) - x) ^3 * x ^2 +
              (1417289049488 / 6344721 : ℝ) * ((41 / 267 : ℝ) - x) ^2 * x ^3 +
              (267532439729536 / 5082121521 : ℝ) * ((41 / 267 : ℝ) - x) * x ^4 +
              (6101070450112 / 1356926446107 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (65856 : ℝ) * ((41 / 267 : ℝ) - x) ^5 +
              (22234240 / 89 : ℝ) * ((41 / 267 : ℝ) - x) ^4 * x +
              (25286944816 / 71289 : ℝ) * ((41 / 267 : ℝ) - x) ^3 * x ^2 +
              (1417289049488 / 6344721 : ℝ) * ((41 / 267 : ℝ) - x) ^2 * x ^3 +
              (267532439729536 / 5082121521 : ℝ) * ((41 / 267 : ℝ) - x) * x ^4 +
              (6101070450112 / 1356926446107 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (43 / 280 : ℝ) := by linarith
        have hb : 0 ≤ (98 / 111 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((98 / 111 : ℝ) - (43 / 280 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((98 / 111 : ℝ) - (43 / 280 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((98 / 111 : ℝ) - (43 / 280 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x =
            (4691510461 / 53782400000 : ℝ) * ((98 / 111 : ℝ) - x) ^5 +
              (10656233419038343 / 42641760000 : ℝ) * ((98 / 111 : ℝ) - x) ^4 * (x - (43 / 280 : ℝ)) +
              (41648428235777 / 58695875 : ℝ) * ((98 / 111 : ℝ) - x) ^3 * (x - (43 / 280 : ℝ)) ^2 +
              (71201489489477 / 106371300 : ℝ) * ((98 / 111 : ℝ) - x) ^2 * (x - (43 / 280 : ℝ)) ^3 +
              (4303937068928 / 20514465 : ℝ) * ((98 / 111 : ℝ) - x) * (x - (43 / 280 : ℝ)) ^4 +
              (145786788224 / 16850581551 : ℝ) * (x - (43 / 280 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (181 / 205 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (181 / 205 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (181 / 205 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (181 / 205 : ℝ)) ^ 5 * pairDerivPoly 14 112 108 24 208 x =
            -((1443957477376 / 362050628125 : ℝ) * ((1 : ℝ) - x) ^5 +
              (59508007227392 / 1766100625 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (181 / 205 : ℝ)) +
              (1198470132736 / 8615125 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (181 / 205 : ℝ)) ^2 +
              (9037253632 / 42025 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (181 / 205 : ℝ)) ^3 +
              (30239744 / 205 : ℝ) * ((1 : ℝ) - x) * (x - (181 / 205 : ℝ)) ^4 +
              (37888 : ℝ) * (x - (181 / 205 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (1443957477376 / 362050628125 : ℝ) * ((1 : ℝ) - x) ^5 +
              (59508007227392 / 1766100625 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (181 / 205 : ℝ)) +
              (1198470132736 / 8615125 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (181 / 205 : ℝ)) ^2 +
              (9037253632 / 42025 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (181 / 205 : ℝ)) ^3 +
              (30239744 / 205 : ℝ) * ((1 : ℝ) - x) * (x - (181 / 205 : ℝ)) ^4 +
              (37888 : ℝ) * (x - (181 / 205 : ℝ)) ^5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-! ## §2  Unconditional Prime-Free Multi-Rank Log Bound (`< 396.0000`) -/

def B_pf_fourteen_W : ℚ := 396

def caps_14_w7_1_pairs : List (ℕ × ℕ) :=
  [(1, 80), (99, 4000), (37, 1000), (99, 2000), (63, 1000), (311, 4000), (377, 4000), (113, 1000), (539, 4000), (129, 800), (781, 4000), (969, 4000), (0, 1)]
def caps_14_w7_1 : List ℚ := ratCapsToList caps_14_w7_1_pairs
theorem caps_14_w7_1_ok : checkRatCapsNat 14 128 7 1 caps_14_w7_1_pairs = true := by
  decide +kernel

def chain_14_pf_i0_r3 : WIntervalChainRat := {
  r := 3,
  X := 352800 / 3427,
  Dcell := 45,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000],
    B' := 40931 / 100,
    cert := { m := 818, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 8492800000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 17 / 1000, 47 / 2000, 31 / 1000, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15],
        ds := [1959 / 10000000, 6553 / 10000000, 4369 / 5000000, 11651 / 10000000, 3107 / 2000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000],
        B' := 19999 / 50,
        cert := { m := 799, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 9), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 792, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 2239800000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 17 / 1000, 13 / 500, 31 / 1000, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15],
        ds := [36 / 78125, 48 / 78125, 8193 / 10000000, 2731 / 2500000, 7283 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000],
        B' := 1979 / 5,
        cert := { m := 791, r := 3 / 5, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_pf_i0_r3_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 1 []
      B_pf_fourteen_W none caps_14_w7_1 chain_14_pf_i0_r3 = true := by
  decide +kernel

def chain_14_pf_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 4586400 / 2609,
  Dcell := 585,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 10122 / 25,
    cert := { m := 809, r := 19 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [21 / 2000, 17 / 1000, 47 / 2000, 31 / 1000, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
        ds := [4409 / 10000000, 247 / 400000, 4117 / 5000000, 10979 / 10000000, 14639 / 10000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
        B' := 19577 / 50,
        cert := { m := 783, r := 2 / 25, t := 2 }
      },
      closures := [
        ((1, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 9), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 792, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_pf_i0_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 1 []
      B_pf_fourteen_W none caps_14_w7_1 chain_14_pf_i0_r4 = true := by
  decide +kernel

def chain_14_pf_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 1973,
  Dcell := 7605,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 19809 / 50,
    cert := { m := 792, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 21 / 1000, 61 / 2000, 31 / 1000, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
        ds := [36 / 78125, 48 / 78125, 8193 / 10000000, 2731 / 2500000, 7283 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
        B' := 19133 / 50,
        cert := { m := 765, r := 8 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 9), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 792, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_pf_i0_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 1 []
      B_pf_fourteen_W none caps_14_w7_1 chain_14_pf_i0_r5 = true := by
  decide +kernel

def chain_14_pf_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000],
    B' := 19181 / 50,
    cert := { m := 767, r := 6 / 25, t := 4 }
  },
  steps := []
}

theorem chain_14_pf_i0_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 1 []
      B_pf_fourteen_W none caps_14_w7_1 chain_14_pf_i0_r6 = true := by
  decide +kernel

def chain_14_pf_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000],
    B' := 9187 / 25,
    cert := { m := 734, r := 24 / 25, t := 6 }
  },
  steps := []
}

theorem chain_14_pf_i0_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 1 []
      B_pf_fourteen_W none caps_14_w7_1 chain_14_pf_i0_r7 = true := by
  decide +kernel

def chain_14_pf_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000],
    B' := 35267 / 100,
    cert := { m := 705, r := 17 / 50, t := 4 }
  },
  steps := []
}

theorem chain_14_pf_i0_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 1 []
      B_pf_fourteen_W none caps_14_w7_1 chain_14_pf_i0_r8 = true := by
  decide +kernel

def chain_14_pf_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000],
    B' := 8802 / 25,
    cert := { m := 704, r := 4 / 25, t := 2 }
  },
  steps := []
}

theorem chain_14_pf_i0_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 1 []
      B_pf_fourteen_W none caps_14_w7_1 chain_14_pf_i0_r9 = true := by
  decide +kernel

private def Wlo_14_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_14_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 7

private def capsOf_14_pf (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_14_w7_1

private def chainOf_14_pf (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_14_pf_i0_r3
  | _, 1 => chain_14_pf_i0_r4
  | _, 2 => chain_14_pf_i0_r5
  | _, 3 => chain_14_pf_i0_r6
  | _, 4 => chain_14_pf_i0_r7
  | _, 5 => chain_14_pf_i0_r8
  | _, _ => chain_14_pf_i0_r9

private def ivList_14_pf : List (Fin 1) := List.finRange 1

/-- **Unconditional Prime-Free Multi-Rank `W`-Sliced Log Bound for `n = 14` (`k = 15`):**
Proves `Real.log (speedProd v : ℝ) < 396.0000` with ZERO `GenumCaps` and ZERO `hcell`/`hcoloop`. -/
theorem log_speedProd_lt_fourteen_multirank_W
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 14 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_pf_fourteen_W : ℝ) := by
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 14) (M := 128)
    (by omega) hprev v hv hprim
    (D := 1) (N_Q := 1) (Q := ∅) (facs := [])
    (tab := GcdShiftGen.dmaxTable 14) (Mn := StagedCellsLow.sharpM_14)
    (B_mid := B_pf_fourteen_W) (B_prior := none)
    (by omega) (by intro q hq; simp at hq) (by simp)
    checkDvdFacs_one_ok (by simp) GcdShiftGen.checkDmaxTable_14_ok sharpM_14_bound_staged
    (fun _ h => by cases h)
    ivList_14_pf Wlo_14_pf Whi_14_pf capsOf_14_pf (fun _ => Fin 7) chainOf_14_pf
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_14_pf], by norm_num [Wlo_14_pf]; linarith, by norm_num [Whi_14_pf]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (3 : ℝ) ≤ rieszDelta 14 := by
      have h := rieszDelta_fourteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge3
      (n := 14) (r_hi := 9) (by omega) hδ
      scCap14 10604499373 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap14 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap14 r a ≤ (chainOf_14_pf iv ⟨r - 3, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap14 3 a ≤ 45 := scCap14_P_rowCap_3 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap14 4 a ≤ 585 := scCap14_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap14 5 a ≤ 7605 := scCap14_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap14 6 a ≤ 98865 := scCap14_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap14 7 a ≤ 1285245 := scCap14_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap14 8 a ≤ 33046166 := scCap14_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap14 9 a ≤ 10604499373 := scCap14_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_14_pf iv ⟨r - 3, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 3, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 14) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_14_pf iv ⟨6, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_14_pf iv ⟨6, by omega⟩).Dcell = 10604499373 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_14_pf ⟨0, hiv⟩ ⟨0, hck⟩ = chain_14_pf_i0_r3 from rfl]; dsimp only [chain_14_pf_i0_r3]
        exact MultiRankShapeCert.schurW (by omega) (3427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r3 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_pf ⟨0, hiv⟩ ⟨1, hck⟩ = chain_14_pf_i0_r4 from rfl]; dsimp only [chain_14_pf_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2609 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_pf ⟨0, hiv⟩ ⟨2, hck⟩ = chain_14_pf_i0_r5 from rfl]; dsimp only [chain_14_pf_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1973 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_pf ⟨0, hiv⟩ ⟨3, hck⟩ = chain_14_pf_i0_r6 from rfl]; dsimp only [chain_14_pf_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_pf ⟨0, hiv⟩ ⟨4, hck⟩ = chain_14_pf_i0_r7 from rfl]; dsimp only [chain_14_pf_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_pf ⟨0, hiv⟩ ⟨5, hck⟩ = chain_14_pf_i0_r8 from rfl]; dsimp only [chain_14_pf_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_pf ⟨0, hiv⟩ ⟨6, hck⟩ = chain_14_pf_i0_r9 from rfl]; dsimp only [chain_14_pf_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_14_w7_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_pf, caps_14_w7_1] using hRle) (by simpa [capsOf_14_pf, caps_14_w7_1] using hcap_ne) s hs
      simpa [Whi_14_pf] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_14_pf_i0_r3_ok
      · exact chain_14_pf_i0_r4_ok
      · exact chain_14_pf_i0_r5_ok
      · exact chain_14_pf_i0_r6_ok
      · exact chain_14_pf_i0_r7_ok
      · exact chain_14_pf_i0_r8_ok
      · exact chain_14_pf_i0_r9_ok

/-! ## §3  Track `P` (Pure-Kernel, Zero `GenumCaps`, `56` primes, `B_tgt = 339.5000`) -/

def B_tgt_fourteen_W_P : ℚ := 679 / 2
def primes_fourteen_W_P : List ℕ := [
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 251, 257, 263, 269, 271, 277,
  281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
  383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
  479, 487, 491, 509, 521, 523, 541, 547
]
def NQ_fourteen_W_P : ℕ := 7894422644981608218563527147635067318589711524673471160050944891040677191286030634725764117734862632297191703444725279740019259120771999500631
def modulus_fourteen_W_P : ℕ := 2844834144345572337641552642921772858926988445031332067235958500935418432651833999529776357466935098174616002253341201807113340216761397740047387160

theorem primes_fourteen_W_P_primeCert_ok :
    StagedCells.checkPrimeCert 360360 B_tgt_fourteen_W_P primes_fourteen_W_P
      340 8 62 1000 modulus_fourteen_W_P = true := by
  decide +kernel

private theorem mod_fourteen_W_P_eq : 360360 * NQ_fourteen_W_P = modulus_fourteen_W_P := by
  decide +kernel

def B_mid0_fourteen_W_P : ℚ := 359

def chain_14_P_m0_r0 : WIntervalChainRat := {
  r := 0,
  X := 784 / 961,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
    B' := 20669 / 50,
    cert := { m := 826, r := 19 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 42583000000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 17 / 1000, 31 / 1000, 41 / 1000, 107 / 2000, 141 / 2000, 8 / 105, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 2191 / 5000000, 6269 / 10000000, 143 / 62500, 30507 / 10000000, 40677 / 10000000, 13559 / 2500000, 14463 / 2000000, 167783 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 8127 / 20,
        cert := { m := 812, r := 7 / 10, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 718, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((4, 9), .pdd (17400) { m := 826, r := 0, t := 1 } 414 0 0 1),
        ((4, 10), .dmax { m := 718, r := 0, t := 1 }),
        ((5, 8), .pdd (90900) { m := 826, r := 0, t := 1 } 414 0 0 1),
        ((5, 9), .dmax { m := 718, r := 0, t := 1 }),
        ((6, 7), .pdd (557000) { m := 826, r := 0, t := 1 } 414 0 0 1),
        ((6, 8), .pdd (177000) { m := 826, r := 0, t := 1 } 414 0 0 1),
        ((7, 6), .pdd (4520000) { m := 826, r := 0, t := 1 } 414 1 6 10),
        ((7, 7), .pdd (906000) { m := 826, r := 0, t := 1 } 414 0 0 1)
      ]
    },
    {
      lamPrev := 15598000000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 11 / 500, 4 / 125, 47 / 1000, 11 / 200, 141 / 2000, 2 / 25, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 2191 / 5000000, 3517 / 2500000, 21597 / 10000000, 16587 / 5000000, 5529 / 1250000, 1843 / 312500, 15727 / 2000000, 28797 / 2000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 19991 / 50,
        cert := { m := 799, r := 16 / 25, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (2230) { m := 812, r := 7 / 10, t := 2 } 407 4 16 100),
        ((3, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((4, 8), .pdd (20300) { m := 812, r := 7 / 10, t := 2 } 407 2 32 100),
        ((4, 9), .pdd (9390) { m := 812, r := 0, t := 1 } 407 0 0 1),
        ((4, 10), .dmax { m := 718, r := 0, t := 1 }),
        ((5, 7), .pdd (105000) { m := 812, r := 7 / 10, t := 2 } 407 4 16 100),
        ((5, 8), .pdd (37300) { m := 812, r := 0, t := 1 } 407 0 0 1),
        ((5, 9), .dmax { m := 718, r := 0, t := 1 }),
        ((6, 6), .pdd (1050000) { m := 812, r := 7 / 10, t := 4 } 407 32 203 10000),
        ((6, 7), .pdd (245000) { m := 812, r := 0, t := 1 } 407 0 0 1),
        ((6, 8), .pdd (87100) { m := 812, r := 0, t := 1 } 407 0 0 1),
        ((8, 5), .pdd (34000000) { m := 812, r := 7 / 10, t := 2 } 407 4 16 100),
        ((8, 6), .pdd (3790000) { m := 812, r := 0, t := 1 } 407 0 0 1)
      ]
    },
    {
      lamPrev := 6137100000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 47 / 2000, 81 / 2000, 107 / 2000, 17 / 250, 141 / 2000, 47 / 500, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 2191 / 5000000, 8399 / 5000000, 27261 / 10000000, 36349 / 10000000, 24233 / 5000000, 32311 / 5000000, 17243 / 2000000, 57477 / 5000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 9899 / 25,
        cert := { m := 791, r := 23 / 25, t := 6 }
      },
      closures := [
        ((3, 10), .pdd (1300) { m := 799, r := 0, t := 1 } 400 0 0 1),
        ((3, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((4, 8), .pdd (7970) { m := 799, r := 3 / 5, t := 2 } 400 1 1 10),
        ((4, 9), .pdd (3970) { m := 799, r := 0, t := 1 } 400 0 0 1),
        ((4, 10), .dmax { m := 718, r := 0, t := 1 }),
        ((5, 7), .pdd (41200) { m := 799, r := 0, t := 1 } 400 0 0 1),
        ((5, 8), .pdd (16200) { m := 799, r := 0, t := 1 } 400 0 0 1),
        ((5, 9), .dmax { m := 718, r := 0, t := 1 }),
        ((6, 6), .pdd (288000) { m := 799, r := 3 / 5, t := 2 } 400 1 18 100),
        ((6, 7), .pdd (77400) { m := 799, r := 0, t := 1 } 400 0 0 1),
        ((6, 8), .pdd (30400) { m := 799, r := 0, t := 1 } 400 0 0 1),
        ((8, 5), .pdd (7490000) { m := 799, r := 0, t := 1 } 400 0 0 1),
        ((8, 6), .pdd (1030000) { m := 799, r := 0, t := 1 } 400 0 0 1)
      ]
    },
    {
      lamPrev := 3536000000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 1 / 80, 3 / 125, 41 / 1000, 107 / 2000, 141 / 2000, 19 / 250, 47 / 500, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 2671 / 5000000, 4197 / 2500000, 13601 / 5000000, 3627 / 1000000, 1209 / 250000, 403 / 62500, 42987 / 5000000, 14329 / 1250000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 9867 / 25,
        cert := { m := 789, r := 9 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 718, r := 0, t := 1 }),
        ((3, 9), .pdd (1590) { m := 791, r := 9 / 10, t := 4 } 396 0 0 1),
        ((3, 10), .pdd (959) { m := 791, r := 0, t := 1 } 396 0 0 1),
        ((3, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((4, 8), .pdd (5480) { m := 791, r := 0, t := 1 } 396 0 0 1),
        ((4, 9), .pdd (2850) { m := 791, r := 0, t := 1 } 396 0 0 1),
        ((4, 10), .dmax { m := 718, r := 0, t := 1 }),
        ((6, 6), .pdd (162000) { m := 791, r := 0, t := 1 } 396 0 0 1),
        ((6, 7), .pdd (47200) { m := 791, r := 0, t := 1 } 396 0 0 1),
        ((6, 8), .pdd (19700) { m := 791, r := 0, t := 1 } 396 0 0 1),
        ((7, 5), .pdd (2500000) { m := 791, r := 9 / 10, t := 4 } 396 1 4 100),
        ((7, 6), .pdd (391000) { m := 791, r := 0, t := 1 } 396 0 0 1),
        ((7, 7), .pdd (114000) { m := 791, r := 0, t := 1 } 396 0 0 1)
      ]
    },
    {
      lamPrev := 2944200000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 27 / 2000, 1 / 40, 41 / 1000, 107 / 2000, 141 / 2000, 159 / 2000, 47 / 500, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 3191 / 5000000, 4427 / 2500000, 1353 / 500000, 36081 / 10000000, 12027 / 2500000, 12829 / 2000000, 85527 / 10000000, 28509 / 2500000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 9832 / 25,
        cert := { m := 786, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 718, r := 0, t := 1 }),
        ((3, 9), .pdd (1370) { m := 789, r := 0, t := 1 } 395 1 3 10),
        ((3, 10), .pdd (838) { m := 789, r := 0, t := 1 } 395 0 0 1),
        ((3, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((7, 5), .pdd (1820000) { m := 789, r := 9 / 25, t := 2 } 395 4 8 100),
        ((7, 6), .pdd (296000) { m := 789, r := 0, t := 1 } 395 0 0 1),
        ((7, 7), .pdd (89000) { m := 789, r := 0, t := 1 } 395 0 0 1)
      ]
    },
    {
      lamPrev := 2410700000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 7 / 500, 53 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 167 / 2000, 47 / 500, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 1733 / 2500000, 10067 / 5000000, 13423 / 5000000, 7159 / 2000000, 47727 / 10000000, 15909 / 2500000, 5303 / 625000, 113131 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 39213 / 100,
        cert := { m := 784, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 718, r := 0, t := 1 }),
        ((3, 9), .pdd (1150) { m := 786, r := 0, t := 1 } 394 2 36 100),
        ((3, 10), .pdd (712) { m := 786, r := 0, t := 1 } 394 0 0 1),
        ((3, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((7, 5), .pdd (1280000) { m := 786, r := 1 / 2, t := 2 } 394 32 225 10000),
        ((7, 6), .pdd (219000) { m := 786, r := 0, t := 1 } 394 0 0 1),
        ((7, 7), .pdd (67800) { m := 786, r := 0, t := 1 } 394 0 0 1)
      ]
    },
    {
      lamPrev := 2047500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 3 / 200, 7 / 250, 41 / 1000, 107 / 2000, 141 / 2000, 87 / 1000, 47 / 500, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 2023 / 2500000, 10037 / 5000000, 13383 / 5000000, 4461 / 1250000, 9517 / 2000000, 63447 / 10000000, 84597 / 10000000, 28199 / 2500000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 1956 / 5,
        cert := { m := 782, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 718, r := 0, t := 1 }),
        ((3, 9), .pdd (990) { m := 784, r := 0, t := 1 } 393 4 217 1000),
        ((3, 10), .pdd (618) { m := 784, r := 0, t := 1 } 393 0 0 1),
        ((3, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((7, 5), .pdd (963000) { m := 784, r := 1 / 5, t := 2 } 393 32 27 1000),
        ((7, 6), .pdd (171000) { m := 784, r := 0, t := 1 } 393 0 0 1),
        ((7, 7), .pdd (54100) { m := 784, r := 0, t := 1 } 393 0 0 1)
      ]
    },
    {
      lamPrev := 1791000000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 31 / 2000, 29 / 1000, 41 / 1000, 107 / 2000, 141 / 2000, 9 / 100, 47 / 500, 203 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 4351 / 5000000, 2583 / 1250000, 861 / 312500, 287 / 78125, 24491 / 5000000, 6531 / 1000000, 87081 / 10000000, 29027 / 2500000, 298991 / 10000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 7791 / 20,
        cert := { m := 779, r := 1 / 10, t := 2 }
      },
      closures := [
        ((2, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 718, r := 0, t := 1 }),
        ((3, 9), .pdd (885) { m := 782, r := 0, t := 1 } 392 4 2 10),
        ((3, 10), .pdd (557) { m := 782, r := 0, t := 1 } 392 0 0 1),
        ((3, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((7, 5), .pdd (763000) { m := 782, r := 2 / 5, t := 2 } 392 16 5 100),
        ((7, 6), .pdd (139000) { m := 782, r := 0, t := 1 } 392 0 0 1),
        ((7, 7), .pdd (45100) { m := 782, r := 0, t := 1 } 392 0 0 1),
        ((9, 4), .pdd (69400000) { m := 782, r := 2 / 5, t := 4 } 392 64 125 10000),
        ((9, 5), .pdd (3990000) { m := 782, r := 0, t := 1 } 392 0 0 1)
      ]
    },
    {
      lamPrev := 1415000000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 31 / 1000, 21 / 500, 113 / 2000, 141 / 2000, 377 / 4000, 47 / 500, 43 / 400, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 10651 / 10000000, 23139 / 10000000, 7713 / 2500000, 41137 / 10000000, 1097 / 200000, 36567 / 5000000, 12189 / 1250000, 4063 / 312500, 62209 / 2500000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 38387 / 100,
        cert := { m := 767, r := 37 / 50, t := 6 }
      },
      closures := [
        ((2, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 718, r := 0, t := 1 }),
        ((3, 9), .pdd (721) { m := 779, r := 0, t := 1 } 390 1 4 10),
        ((3, 10), .pdd (461) { m := 779, r := 0, t := 1 } 390 0 0 1),
        ((3, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((4, 7), .pdd (6340) { m := 779, r := 1 / 10, t := 2 } 390 8 56 1000),
        ((4, 8), .pdd (2920) { m := 779, r := 0, t := 1 } 390 0 0 1),
        ((4, 9), .pdd (1640) { m := 779, r := 0, t := 1 } 390 0 0 1),
        ((4, 10), .dmax { m := 718, r := 0, t := 1 }),
        ((5, 6), .pdd (36700) { m := 779, r := 0, t := 1 } 390 4 11 100),
        ((5, 7), .pdd (12300) { m := 779, r := 0, t := 1 } 390 0 0 1),
        ((5, 8), .pdd (5670) { m := 779, r := 0, t := 1 } 390 0 0 1),
        ((5, 9), .dmax { m := 718, r := 0, t := 1 }),
        ((7, 5), .pdd (521000) { m := 779, r := 0, t := 1 } 390 1 4 10),
        ((7, 6), .pdd (100000) { m := 779, r := 0, t := 1 } 390 0 0 1),
        ((7, 7), .pdd (33700) { m := 779, r := 0, t := 1 } 390 0 0 1),
        ((9, 4), .pdd (40500000) { m := 779, r := 0, t := 1 } 390 4 11 100),
        ((9, 5), .pdd (2550000) { m := 779, r := 0, t := 1 } 390 0 0 1)
      ]
    },
    {
      lamPrev := 629160000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 17 / 1000, 31 / 1000, 99 / 2000, 63 / 1000, 153 / 2000, 377 / 4000, 193 / 2000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1689 / 10000000, 9869 / 10000000, 12969 / 5000000, 4323 / 1250000, 46113 / 10000000, 12297 / 2000000, 4099 / 500000, 109307 / 10000000, 145743 / 10000000, 48581 / 2500000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 18809 / 50,
        cert := { m := 752, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 718, r := 0, t := 1 }),
        ((4, 7), .pdd (2720) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((4, 8), .pdd (1370) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((4, 9), .pdd (820) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((4, 10), .dmax { m := 718, r := 0, t := 1 }),
        ((5, 6), .pdd (14500) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((5, 7), .pdd (5500) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((5, 8), .pdd (2770) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((5, 9), .dmax { m := 718, r := 0, t := 1 }),
        ((6, 5), .pdd (122000) { m := 767, r := 7 / 10, t := 4 } 384 1 13 100),
        ((6, 6), .pdd (28300) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((6, 7), .pdd (10700) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((6, 8), .pdd (5400) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((8, 4), .pdd (6080000) { m := 767, r := 7 / 10, t := 4 } 384 1 13 100),
        ((8, 5), .pdd (521000) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((8, 6), .pdd (121000) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((9, 4), .pdd (6570000) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((9, 5), .pdd (563000) { m := 767, r := 0, t := 1 } 384 0 0 1)
      ]
    },
    {
      lamPrev := 209720000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 9 / 500, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1959 / 10000000, 5499 / 5000000, 12943 / 5000000, 6903 / 2000000, 46021 / 10000000, 30681 / 5000000, 10227 / 1250000, 3409 / 312500, 145451 / 10000000, 38787 / 2000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 749 / 2,
        cert := { m := 749, r := 0, t := 1 }
      },
      closures := [
        ((1, 13), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 10), .pdd (157 / 2) { m := 752, r := 0, t := 1 } 377 4 2 10),
        ((2, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 718, r := 0, t := 1 }),
        ((3, 8), .pdd (308) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((3, 9), .pdd (202) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((3, 10), .dmax { m := 718, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((6, 5), .pdd (33800) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((6, 6), .pdd (10100) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((6, 7), .pdd (4510) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((6, 8), .pdd (2560) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((8, 4), .pdd (739000) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((8, 5), .pdd (96000) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((8, 6), .pdd (28500) { m := 752, r := 0, t := 1 } 377 0 0 1)
      ]
    },
    {
      lamPrev := 164870000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 1 / 50, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1959 / 10000000, 7019 / 5000000, 25773 / 10000000, 6873 / 2000000, 2291 / 500000, 30547 / 5000000, 81459 / 10000000, 108613 / 10000000, 72409 / 5000000, 193091 / 10000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 9326 / 25,
        cert := { m := 746, r := 2 / 25, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (323 / 5) { m := 749, r := 0, t := 1 } 375 2 25 100),
        ((2, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 718, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 133760000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 43 / 2000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1959 / 10000000, 1033 / 625000, 25681 / 10000000, 17121 / 5000000, 45657 / 10000000, 15219 / 2500000, 5073 / 625000, 1691 / 156250, 144299 / 10000000, 192399 / 10000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 37209 / 100,
        cert := { m := 744, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (553 / 10) { m := 746, r := 0, t := 1 } 374 4 24 100),
        ((2, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 718, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 116910000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 23 / 1000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 11 / 80, 11 / 60, 4 / 15, 13 / 30],
        ds := [1959 / 10000000, 9599 / 5000000, 3407 / 1250000, 18171 / 5000000, 6057 / 1250000, 2019 / 312500, 17229 / 2000000, 5743 / 500000, 153147 / 10000000, 51049 / 2500000, 117627 / 2000000, 29997 / 200000, 23331 / 50000],
        B' := 36823 / 100,
        cert := { m := 736, r := 23 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (246 / 5) { m := 744, r := 9 / 50, t := 2 } 373 64 142 10000),
        ((2, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 718, r := 0, t := 1 }),
        ((10, 3), .pdd (41200000) { m := 744, r := 1 / 10, t := 2 } 373 32 284 10000),
        ((10, 4), .pdd (1040000) { m := 744, r := 0, t := 1 } 373 0 0 1)
      ]
    },
    {
      lamPrev := 67323000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 47 / 2000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 129 / 800, 377 / 2000, 4 / 15, 13 / 30],
        ds := [3609 / 10000000, 9239 / 5000000, 32533 / 10000000, 21689 / 5000000, 297 / 50000, 99 / 12500, 105601 / 10000000, 70401 / 5000000, 23467 / 1250000, 321601 / 10000000, 214401 / 5000000, 355753 / 2500000, 23331 / 50000],
        B' := 17701 / 50,
        cert := { m := 708, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 12), .dmax { m := 718, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 10), .pdd (367 / 10) { m := 736, r := 0, t := 1 } 369 0 0 1),
        ((2, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 718, r := 0, t := 1 }),
        ((10, 3), .pdd (6740000) { m := 736, r := 0, t := 1 } 369 1 7 10),
        ((10, 4), .pdd (259000) { m := 736, r := 0, t := 1 } 369 0 0 1),
        ((11, 3), .pdd (8740000) { m := 736, r := 0, t := 1 } 369 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_m0_r0_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_mid0_fourteen_W_P none caps_14_w7_1 chain_14_P_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_fourteen_W_P_m0
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fourteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 14 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_fourteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_fourteen_W_P primes_fourteen_W_P
    340 8 62 1000 modulus_fourteen_W_P primes_fourteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_P.toFinset, q) = NQ_fourteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_P_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 14) (M := 128)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_fourteen_W_P) (Q := primes_fourteen_W_P.toFinset) (facs := facsBase14)
    (tab := GcdShiftGen.dmaxTable 14) (Mn := StagedCellsLow.sharpM_14)
    (B_mid := B_mid0_fourteen_W_P) (H0 := 961) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_14_ok hdvd GcdShiftGen.checkDmaxTable_14_ok sharpM_14_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_14_w7_1 chain_14_P_m0_r0
    rfl (by norm_num [chain_14_P_m0_r0]) rfl (by norm_num [chain_14_P_m0_r0])
    (fun k₀ hmax => h0_shape_fourteen_961 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_14_P_m0_r0, caps_14_w7_1] using rppAllOKWRat_of_checkRatCapsNat caps_14_w7_1_ok j hj1 hjle R hR0
        (by simpa [caps_14_w7_1] using hRle) (by simpa [caps_14_w7_1] using hcap_ne) s hs)
    chain_14_P_m0_r0_ok

def B_mid1_fourteen_W_P : ℚ := 352

def chain_14_P_m1_r0 : WIntervalChainRat := {
  r := 0,
  X := 784 / 961,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
    B' := 20669 / 50,
    cert := { m := 826, r := 19 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 42583000000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 41 / 2000, 4 / 125, 6 / 125, 117 / 2000, 141 / 2000, 181 / 2000, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 33 / 100000, 63 / 50000, 24147 / 10000000, 37233 / 10000000, 12411 / 2500000, 4137 / 625000, 88257 / 10000000, 29419 / 2500000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 39997 / 100,
        cert := { m := 799, r := 47 / 50, t := 6 }
      },
      closures := [
        ((3, 10), .pdd (117 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((3, 11), .dmax { m := 704, r := 0, t := 1 }),
        ((4, 8), .pdd (116 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((4, 9), .pdd (121 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((4, 10), .dmax { m := 704, r := 0, t := 1 }),
        ((5, 7), .pdd (79 / 2) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((5, 8), .pdd (41) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((5, 9), .pdd (214 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 6), .pdd (411 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 7), .pdd (421 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 8), .pdd (437 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((7, 6), .pdd (161) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((7, 7), .pdd (165) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((8, 5), .pdd (244) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((8, 6), .pdd (239) { m := 718, r := 0, t := 1 } 359 0 0 1)
      ]
    },
    {
      lamPrev := 6275100000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 49 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 11 / 125, 47 / 500, 107 / 1000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 2191 / 5000000, 9359 / 5000000, 15657 / 5000000, 41753 / 10000000, 55671 / 10000000, 74229 / 10000000, 24743 / 2500000, 131963 / 10000000, 81 / 3200, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 39083 / 100,
        cert := { m := 781, r := 33 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 704, r := 0, t := 1 }),
        ((3, 9), .pdd (157 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((3, 10), .pdd (31 / 2) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((3, 11), .dmax { m := 704, r := 0, t := 1 }),
        ((4, 8), .pdd (59 / 2) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((4, 9), .pdd (144 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((4, 10), .dmax { m := 704, r := 0, t := 1 }),
        ((5, 7), .pdd (639 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((5, 8), .pdd (61) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((5, 9), .pdd (298 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 6), .pdd (121) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 7), .pdd (111) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 8), .pdd (106) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((7, 5), .pdd (245) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((7, 6), .pdd (205) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((7, 7), .pdd (188) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((8, 5), .pdd (560) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((8, 6), .pdd (470) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((9, 4), .pdd (1520) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((9, 5), .pdd (1030) { m := 718, r := 0, t := 1 } 359 0 0 1)
      ]
    },
    {
      lamPrev := 1699900000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 13 / 1000, 31 / 1000, 6 / 125, 63 / 1000, 149 / 2000, 377 / 4000, 101 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 1463 / 2500000, 5223 / 2000000, 34821 / 10000000, 46429 / 10000000, 30953 / 5000000, 41271 / 5000000, 110057 / 10000000, 146743 / 10000000, 97829 / 5000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 19191 / 50,
        cert := { m := 767, r := 16 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (907 / 100) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((2, 12), .dmax { m := 704, r := 0, t := 1 }),
        ((3, 9), .pdd (35 / 2) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((3, 10), .pdd (167 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((3, 11), .dmax { m := 704, r := 0, t := 1 }),
        ((4, 7), .pdd (391 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((4, 8), .pdd (353 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((4, 9), .pdd (33) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((4, 10), .dmax { m := 704, r := 0, t := 1 }),
        ((5, 6), .pdd (893 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((5, 7), .pdd (379 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((5, 8), .pdd (342 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((5, 9), .pdd (639 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 5), .pdd (245) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 6), .pdd (184) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 7), .pdd (156) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 8), .pdd (141) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((7, 5), .pdd (392) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((7, 6), .pdd (295) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((7, 7), .pdd (251) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((8, 4), .pdd (1510) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((8, 5), .pdd (869) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((8, 6), .pdd (655) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((9, 4), .pdd (1850) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((9, 5), .pdd (1070) { m := 718, r := 0, t := 1 } 359 0 0 1)
      ]
    },
    {
      lamPrev := 624270000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 17 / 500, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 10651 / 10000000, 12969 / 5000000, 4323 / 1250000, 46113 / 10000000, 12297 / 2000000, 4099 / 500000, 109307 / 10000000, 145743 / 10000000, 48581 / 2500000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 38001 / 100,
        cert := { m := 760, r := 1 / 50, t := 2 }
      },
      closures := [
        ((2, 11), .pdd (939 / 100) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((2, 12), .dmax { m := 704, r := 0, t := 1 }),
        ((3, 8), .pdd (231 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((3, 9), .pdd (209 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((3, 10), .pdd (97 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((3, 11), .dmax { m := 704, r := 0, t := 1 }),
        ((4, 7), .pdd (266 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((4, 8), .pdd (46) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((4, 9), .pdd (83 / 2) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((4, 10), .dmax { m := 704, r := 0, t := 1 }),
        ((6, 5), .pdd (365) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 6), .pdd (254) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 7), .pdd (203) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 8), .pdd (175) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((8, 4), .pdd (2040) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((8, 5), .pdd (1040) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((8, 6), .pdd (720) { m := 718, r := 0, t := 1 } 359 0 0 1)
      ]
    },
    {
      lamPrev := 362250000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 17 / 1000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [999 / 10000000, 5279 / 5000000, 12969 / 5000000, 4323 / 1250000, 46113 / 10000000, 12297 / 2000000, 4099 / 500000, 109307 / 10000000, 145743 / 10000000, 48581 / 2500000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 37939 / 100,
        cert := { m := 758, r := 39 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 704, r := 0, t := 1 }),
        ((3, 8), .pdd (25) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((3, 9), .pdd (221 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((3, 10), .pdd (203 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((3, 11), .dmax { m := 704, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 331420000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 17 / 1000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 269 / 2000, 11 / 60, 4 / 15, 13 / 30],
        ds := [999 / 10000000, 5279 / 5000000, 26401 / 10000000, 17601 / 5000000, 46937 / 10000000, 62583 / 10000000, 16689 / 2000000, 5563 / 500000, 148347 / 10000000, 49449 / 2500000, 155193 / 2500000, 29997 / 200000, 23331 / 50000],
        B' := 18927 / 50,
        cert := { m := 757, r := 2 / 25, t := 2 }
      },
      closures := [
        ((10, 3), .pdd (58700) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((10, 4), .pdd (11100) { m := 718, r := 0, t := 1 } 359 0 0 1)
      ]
    },
    {
      lamPrev := 293440000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 9 / 500, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 69 / 500, 11 / 60, 4 / 15, 13 / 30],
        ds := [1209 / 10000000, 2937 / 2500000, 6941 / 2500000, 37019 / 10000000, 49359 / 10000000, 65813 / 10000000, 87751 / 10000000, 58501 / 5000000, 156003 / 10000000, 41601 / 2000000, 291313 / 5000000, 29997 / 200000, 23331 / 50000],
        B' := 9352 / 25,
        cert := { m := 748, r := 4 / 25, t := 2 }
      },
      closures := [
        ((1, 13), .dmax { m := 704, r := 0, t := 1 }),
        ((2, 10), .pdd (287 / 25) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((2, 11), .dmax { m := 704, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 704, r := 0, t := 1 }),
        ((10, 3), .pdd (59300) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((10, 4), .pdd (10900) { m := 718, r := 0, t := 1 } 359 0 0 1)
      ]
    },
    {
      lamPrev := 155230000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 9 / 400, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 321 / 2000, 377 / 2000, 4 / 15, 13 / 30],
        ds := [1959 / 10000000, 1143 / 625000, 33321 / 10000000, 44429 / 10000000, 297 / 50000, 99 / 12500, 105601 / 10000000, 70401 / 5000000, 23467 / 1250000, 321601 / 10000000, 214401 / 5000000, 355753 / 2500000, 23331 / 50000],
        B' := 35803 / 100,
        cert := { m := 716, r := 3 / 50, t := 2 }
      },
      closures := [
        ((1, 13), .dmax { m := 704, r := 0, t := 1 }),
        ((2, 10), .pdd (5737 / 500) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((2, 11), .dmax { m := 704, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 704, r := 0, t := 1 }),
        ((10, 3), .pdd (58700) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((10, 4), .pdd (9510) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((11, 3), .pdd (75000) { m := 718, r := 0, t := 1 } 359 0 0 1)
      ]
    },
    {
      lamPrev := 15680000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000, 129 / 800, 377 / 2000, 4 / 15, 13 / 30],
        ds := [33 / 62500, 1921 / 1000000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8303 / 1000000, 227 / 20000, 7771 / 500000, 1347 / 62500, 29781 / 1000000, 39709 / 1000000, 142301 / 1000000, 23331 / 50000],
        B' := 8751 / 25,
        cert := { m := 700, r := 2 / 25, t := 2 }
      },
      closures := [
        ((1, 12), .dmax { m := 704, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 704, r := 0, t := 1 }),
        ((2, 9), .pdd (199 / 10) { m := 716, r := 0, t := 1 } 359 0 0 1),
        ((2, 10), .pdd (169 / 10) { m := 716, r := 0, t := 1 } 359 0 0 1),
        ((2, 11), .dmax { m := 704, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 704, r := 0, t := 1 }),
        ((9, 3), .pdd (185000) { m := 716, r := 0, t := 1 } 359 0 0 1),
        ((9, 4), .pdd (21500) { m := 716, r := 0, t := 1 } 359 0 0 1),
        ((9, 5), .pdd (7460) { m := 716, r := 0, t := 1 } 359 0 0 1),
        ((10, 3), .pdd (245000) { m := 716, r := 0, t := 1 } 359 0 0 1),
        ((10, 4), .pdd (28400) { m := 716, r := 0, t := 1 } 359 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_m1_r0_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_mid1_fourteen_W_P (some B_mid0_fourteen_W_P) caps_14_w7_1 chain_14_P_m1_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_fourteen_W_P_m1
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fourteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 14 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_fourteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_fourteen_W_P primes_fourteen_W_P
    340 8 62 1000 modulus_fourteen_W_P primes_fourteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_P.toFinset, q) = NQ_fourteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_P_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 14) (M := 128)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_fourteen_W_P) (Q := primes_fourteen_W_P.toFinset) (facs := facsBase14)
    (tab := GcdShiftGen.dmaxTable 14) (Mn := StagedCellsLow.sharpM_14)
    (B_mid := B_mid1_fourteen_W_P) (H0 := 961) (B_prior := (some B_mid0_fourteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_14_ok hdvd GcdShiftGen.checkDmaxTable_14_ok sharpM_14_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_fourteen_W_P_m0 hprev hprime_divs v hv hprim) (by norm_num)
    caps_14_w7_1 chain_14_P_m1_r0
    rfl (by norm_num [chain_14_P_m1_r0]) rfl (by norm_num [chain_14_P_m1_r0])
    (fun k₀ hmax => h0_shape_fourteen_961 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_14_P_m1_r0, caps_14_w7_1] using rppAllOKWRat_of_checkRatCapsNat caps_14_w7_1_ok j hj1 hjle R hR0
        (by simpa [caps_14_w7_1] using hRle) (by simpa [caps_14_w7_1] using hcap_ne) s hs)
    chain_14_P_m1_r0_ok

def B_mid2_fourteen_W_P : ℚ := 348

def chain_14_P_m2_r0 : WIntervalChainRat := {
  r := 0,
  X := 784 / 961,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
    B' := 20669 / 50,
    cert := { m := 826, r := 19 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 42583000000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 21 / 1000, 33 / 1000, 1 / 20, 61 / 1000, 141 / 2000, 47 / 500, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 33 / 100000, 1343 / 1000000, 25917 / 10000000, 36963 / 10000000, 12321 / 2500000, 4107 / 625000, 87617 / 10000000, 116823 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 39929 / 100,
        cert := { m := 798, r := 29 / 50, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (539 / 100) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((3, 11), .dmax { m := 696, r := 0, t := 1 }),
        ((4, 8), .pdd (171 / 20) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((4, 9), .pdd (10) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((4, 10), .pdd (57 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((5, 7), .pdd (607 / 50) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((5, 8), .pdd (147 / 10) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((5, 9), .pdd (86 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((6, 6), .pdd (201 / 10) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((6, 7), .pdd (51 / 2) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((6, 8), .pdd (154 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((7, 6), .pdd (216 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((7, 7), .pdd (273 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((8, 5), .pdd (431 / 10) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((8, 6), .pdd (115 / 2) { m := 704, r := 0, t := 1 } 352 0 0 1)
      ]
    },
    {
      lamPrev := 5688500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 13 / 500, 41 / 1000, 107 / 2000, 141 / 2000, 377 / 4000, 47 / 500, 233 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 2191 / 5000000, 21747 / 10000000, 33847 / 10000000, 4513 / 1000000, 30087 / 5000000, 80233 / 10000000, 53489 / 5000000, 19159 / 1250000, 204363 / 10000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 38751 / 100,
        cert := { m := 775, r := 1 / 50, t := 2 }
      },
      closures := [
        ((2, 12), .dmax { m := 696, r := 0, t := 1 }),
        ((3, 9), .pdd (327 / 50) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((3, 10), .pdd (141 / 20) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((3, 11), .dmax { m := 696, r := 0, t := 1 }),
        ((4, 8), .pdd (117 / 10) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((4, 9), .pdd (64 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((4, 10), .dmax { m := 696, r := 0, t := 1 }),
        ((5, 7), .pdd (109 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((5, 8), .pdd (121 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((5, 9), .pdd (132 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((6, 6), .pdd (169 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((6, 7), .pdd (38) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((6, 8), .pdd (421 / 10) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((7, 5), .pdd (213 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((7, 6), .pdd (483 / 10) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((7, 7), .pdd (271 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((9, 4), .pdd (147) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((9, 5), .pdd (162) { m := 704, r := 0, t := 1 } 352 0 0 1)
      ]
    },
    {
      lamPrev := 1057600000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 31 / 2000, 31 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 4351 / 5000000, 2601 / 1000000, 34681 / 10000000, 23121 / 5000000, 7707 / 1250000, 2569 / 312500, 109611 / 10000000, 146149 / 10000000, 97433 / 5000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 38127 / 100,
        cert := { m := 762, r := 27 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (113 / 25) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((2, 12), .dmax { m := 696, r := 0, t := 1 }),
        ((3, 9), .pdd (859 / 100) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((3, 10), .pdd (443 / 50) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((3, 11), .dmax { m := 696, r := 0, t := 1 }),
        ((4, 7), .pdd (73 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((4, 8), .pdd (15) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((4, 9), .pdd (31 / 2) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((4, 10), .dmax { m := 696, r := 0, t := 1 }),
        ((5, 6), .pdd (29) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((5, 7), .pdd (59 / 2) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((5, 8), .pdd (152 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((5, 9), .pdd (313 / 10) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((6, 5), .pdd (277 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((6, 6), .pdd (547 / 10) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((6, 7), .pdd (557 / 10) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((6, 8), .pdd (573 / 10) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((8, 4), .pdd (175) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((8, 5), .pdd (157) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((8, 6), .pdd (155) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((9, 4), .pdd (295) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((9, 5), .pdd (264) { m := 704, r := 0, t := 1 } 352 0 0 1)
      ]
    },
    {
      lamPrev := 433620000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 283 / 2000, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 10651 / 10000000, 29267 / 10000000, 39023 / 10000000, 52031 / 10000000, 111 / 16000, 92501 / 10000000, 24667 / 2000000, 164447 / 10000000, 219263 / 10000000, 1087 / 20000, 29997 / 200000, 23331 / 50000],
        B' := 9358 / 25,
        cert := { m := 748, r := 16 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (517 / 100) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((2, 12), .dmax { m := 696, r := 0, t := 1 }),
        ((3, 8), .pdd (909 / 100) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((3, 9), .pdd (909 / 100) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((3, 10), .pdd (183 / 20) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((3, 11), .dmax { m := 696, r := 0, t := 1 }),
        ((10, 3), .pdd (1790) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((10, 4), .pdd (937) { m := 704, r := 0, t := 1 } 352 0 0 1)
      ]
    },
    {
      lamPrev := 160660000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 23 / 1000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000, 129 / 800, 377 / 2000, 4 / 15, 13 / 30],
        ds := [1209 / 10000000, 4987 / 2500000, 32931 / 10000000, 43909 / 10000000, 60743 / 10000000, 41517 / 5000000, 28377 / 2500000, 155421 / 10000000, 1347 / 62500, 148911 / 5000000, 49637 / 1250000, 355753 / 2500000, 23331 / 50000],
        B' := 35939 / 100,
        cert := { m := 718, r := 39 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 696, r := 0, t := 1 }),
        ((2, 10), .pdd (529 / 100) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((2, 11), .pdd (261 / 50) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((2, 12), .dmax { m := 696, r := 0, t := 1 }),
        ((9, 3), .pdd (1930) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((9, 4), .pdd (825) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((9, 5), .pdd (587) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((10, 3), .pdd (2550) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((10, 4), .pdd (1090) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((11, 3), .pdd (3310) { m := 704, r := 0, t := 1 } 352 0 0 1)
      ]
    },
    {
      lamPrev := 19043000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000, 129 / 800, 377 / 2000, 4 / 15, 13 / 30],
        ds := [2559 / 10000000, 1097 / 500000, 15127 / 5000000, 8649 / 2000000, 60743 / 10000000, 41517 / 5000000, 28377 / 2500000, 155421 / 10000000, 1347 / 62500, 148911 / 5000000, 49637 / 1250000, 355753 / 2500000, 23331 / 50000],
        B' := 17709 / 50,
        cert := { m := 708, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 696, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 696, r := 0, t := 1 }),
        ((2, 9), .pdd (917 / 100) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((2, 10), .pdd (847 / 100) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((2, 11), .dmax { m := 696, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 696, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 9040200000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000, 129 / 800, 781 / 4000, 4 / 15, 13 / 30],
        ds := [33 / 62500, 1921 / 1000000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8303 / 1000000, 227 / 20000, 7771 / 500000, 1347 / 62500, 7843 / 250000, 48479 / 1000000, 6597 / 50000, 23331 / 50000],
        B' := 34881 / 100,
        cert := { m := 697, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 696, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 696, r := 0, t := 1 }),
        ((11, 2), .pdd (1790000) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((11, 3), .pdd (30300) { m := 704, r := 0, t := 1 } 352 0 0 1)
      ]
    },
    {
      lamPrev := 4198500000000000000000000,
      nextRow := {
        Rs := [3 / 250, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000, 129 / 800, 781 / 4000, 4 / 15, 13 / 30],
        ds := [23 / 40000, 937 / 500000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8303 / 1000000, 227 / 20000, 7771 / 500000, 1347 / 62500, 7843 / 250000, 48479 / 1000000, 6597 / 50000, 23331 / 50000],
        B' := 17419 / 50,
        cert := { m := 696, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (163 / 50) { m := 697, r := 3 / 5, t := 2 } 349 1 19 100),
        ((1, 12), .dmax { m := 696, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 696, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 3952000000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000, 129 / 800, 781 / 4000, 4 / 15, 13 / 30],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8303 / 1000000, 227 / 20000, 7771 / 500000, 1347 / 62500, 7843 / 250000, 48479 / 1000000, 6597 / 50000, 23331 / 50000],
        B' := 348,
        cert := { m := 696, r := 0, t := 1 }
      },
      closures := [
        ((1, 11), .pdd (313 / 100) { m := 696, r := 19 / 25, t := 2 } 349 4 15 100),
        ((1, 12), .dmax { m := 696, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 696, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_m2_r0_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_mid2_fourteen_W_P (some B_mid1_fourteen_W_P) caps_14_w7_1 chain_14_P_m2_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_fourteen_W_P_m2
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fourteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 14 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_fourteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_fourteen_W_P primes_fourteen_W_P
    340 8 62 1000 modulus_fourteen_W_P primes_fourteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_P.toFinset, q) = NQ_fourteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_P_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 14) (M := 128)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_fourteen_W_P) (Q := primes_fourteen_W_P.toFinset) (facs := facsBase14)
    (tab := GcdShiftGen.dmaxTable 14) (Mn := StagedCellsLow.sharpM_14)
    (B_mid := B_mid2_fourteen_W_P) (H0 := 961) (B_prior := (some B_mid1_fourteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_14_ok hdvd GcdShiftGen.checkDmaxTable_14_ok sharpM_14_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_fourteen_W_P_m1 hprev hprime_divs v hv hprim) (by norm_num)
    caps_14_w7_1 chain_14_P_m2_r0
    rfl (by norm_num [chain_14_P_m2_r0]) rfl (by norm_num [chain_14_P_m2_r0])
    (fun k₀ hmax => h0_shape_fourteen_961 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_14_P_m2_r0, caps_14_w7_1] using rppAllOKWRat_of_checkRatCapsNat caps_14_w7_1_ok j hj1 hjle R hR0
        (by simpa [caps_14_w7_1] using hRle) (by simpa [caps_14_w7_1] using hcap_ne) s hs)
    chain_14_P_m2_r0_ok

def B_mid3_fourteen_W_P : ℚ := 342

def chain_14_P_m3_i0_r3 : WIntervalChainRat := {
  r := 3,
  X := 352800 / 3427,
  Dcell := 45,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000],
    B' := 40931 / 100,
    cert := { m := 818, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 8492800000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 21 / 1000, 33 / 1000, 1 / 20, 123 / 2000, 141 / 2000, 47 / 500, 1 / 10, 2 / 15],
        ds := [453 / 5000000, 33 / 100000, 1343 / 1000000, 25917 / 10000000, 36963 / 10000000, 12321 / 2500000, 4107 / 625000, 87617 / 10000000, 116823 / 10000000, 7777 / 250000],
        B' := 19761 / 50,
        cert := { m := 790, r := 11 / 25, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (86 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .pdd (423 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (241 / 50) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .pdd (151 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 10), .pdd (727 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (25 / 4) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (207 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .pdd (52 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 6), .pdd (9) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 7), .pdd (129 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 8), .pdd (171 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 6), .pdd (98 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 7), .pdd (281 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 5), .pdd (163 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 6), .pdd (261 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1)
      ]
    },
    {
      lamPrev := 1134500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 13 / 500, 41 / 1000, 107 / 2000, 141 / 2000, 377 / 4000, 47 / 500, 237 / 2000, 2 / 15],
        ds := [453 / 5000000, 2191 / 5000000, 21747 / 10000000, 33847 / 10000000, 4513 / 1000000, 30087 / 5000000, 80233 / 10000000, 53489 / 5000000, 19159 / 1250000, 204363 / 10000000],
        B' := 9586 / 25,
        cert := { m := 766, r := 22 / 25, t := 6 }
      },
      closures := [
        ((2, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((3, 9), .pdd (79 / 20) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (9 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((4, 8), .pdd (659 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .pdd (771 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 10), .pdd (879 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (56 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (68 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .pdd (159 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 6), .pdd (77 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 7), .pdd (98 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 8), .pdd (237 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 5), .pdd (161 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 6), .pdd (219 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 7), .pdd (279 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 4), .pdd (391 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 5), .pdd (58) { m := 696, r := 0, t := 1 } 348 0 0 1)
      ]
    },
    {
      lamPrev := 210920000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 33 / 2000, 31 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15],
        ds := [453 / 5000000, 9981 / 10000000, 12981 / 5000000, 34617 / 10000000, 46157 / 10000000, 61543 / 10000000, 41029 / 5000000, 109411 / 10000000, 72941 / 5000000, 19451 / 1000000],
        B' := 18817 / 50,
        cert := { m := 752, r := 17 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (76 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((3, 9), .pdd (519 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (113 / 20) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((4, 7), .pdd (753 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (212 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .pdd (937 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 10), .pdd (51 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 6), .pdd (66 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (76 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (171 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .pdd (189 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 5), .pdd (21) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 6), .pdd (249 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 7), .pdd (287 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 8), .pdd (323 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 4), .pdd (493 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 5), .pdd (119 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 6), .pdd (353 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 4), .pdd (829 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 5), .pdd (100) { m := 696, r := 0, t := 1 } 348 0 0 1)
      ]
    },
    {
      lamPrev := 76514000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 153 / 1000],
        ds := [453 / 5000000, 10651 / 10000000, 33847 / 10000000, 4513 / 1000000, 30087 / 5000000, 10029 / 1250000, 106977 / 10000000, 35659 / 2500000, 95091 / 5000000, 265523 / 10000000],
        B' := 9018 / 25,
        cert := { m := 721, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (373 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((3, 8), .pdd (133 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 9), .pdd (142 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (601 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((10, 3), .pdd (240) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((10, 4), .pdd (216) { m := 696, r := 0, t := 1 } 348 0 0 1)
      ]
    },
    {
      lamPrev := 8206600000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000, 129 / 800],
        ds := [1959 / 10000000, 1127 / 500000, 15127 / 5000000, 8649 / 2000000, 60743 / 10000000, 41517 / 5000000, 28377 / 2500000, 155421 / 10000000, 1347 / 62500, 2451 / 78125],
        B' := 34779 / 100,
        cert := { m := 695, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 684, r := 0, t := 1 }),
        ((2, 9), .pdd (449 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 10), .pdd (447 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((9, 3), .pdd (937) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 4), .pdd (534) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 5), .pdd (433) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((10, 3), .pdd (1240) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((10, 4), .pdd (705) { m := 696, r := 0, t := 1 } 348 0 0 1)
      ]
    },
    {
      lamPrev := 1294800000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000, 129 / 800],
        ds := [33 / 62500, 1921 / 1000000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8303 / 1000000, 227 / 20000, 7771 / 500000, 1347 / 62500, 7843 / 250000],
        B' := 34197 / 100,
        cert := { m := 683, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 684, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_m3_i0_r3_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_mid3_fourteen_W_P (some B_mid2_fourteen_W_P) caps_14_w7_1 chain_14_P_m3_i0_r3 = true := by
  decide +kernel

def chain_14_P_m3_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 4586400 / 2609,
  Dcell := 585,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 10122 / 25,
    cert := { m := 809, r := 19 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 47 / 2000, 9 / 250, 107 / 2000, 133 / 2000, 141 / 2000, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 447 / 250000, 27261 / 10000000, 36349 / 10000000, 24233 / 5000000, 32311 / 5000000, 17243 / 2000000, 57477 / 5000000],
        B' := 38901 / 100,
        cert := { m := 778, r := 1 / 50, t := 2 }
      },
      closures := [
        ((3, 10), .pdd (93 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .pdd (91 / 20) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (483 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .pdd (617 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 10), .pdd (783 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (32 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (208 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .pdd (53 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 6), .pdd (9) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 7), .pdd (63 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 8), .pdd (82 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 6), .pdd (231 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 7), .pdd (162 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 5), .pdd (199 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 6), .pdd (154 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1)
      ]
    },
    {
      lamPrev := 355790000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 7 / 500, 31 / 1000, 87 / 2000, 123 / 2000, 141 / 2000, 377 / 4000, 197 / 2000, 259 / 2000],
        ds := [453 / 5000000, 1733 / 2500000, 27439 / 10000000, 18293 / 5000000, 24391 / 5000000, 65043 / 10000000, 21681 / 2500000, 115633 / 10000000, 282691 / 10000000],
        B' := 36423 / 100,
        cert := { m := 728, r := 23 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (3) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((3, 9), .pdd (203 / 50) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (121 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((4, 7), .pdd (63 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (371 / 50) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .pdd (439 / 50) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 10), .pdd (21 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 6), .pdd (181 / 20) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (111 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (131 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .pdd (77 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 6), .pdd (201 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 7), .pdd (123 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 8), .pdd (29) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 5), .pdd (111 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 6), .pdd (287 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 7), .pdd (351 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 4), .pdd (193 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 5), .pdd (529 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 6), .pdd (341 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 4), .pdd (221 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 5), .pdd (121 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1)
      ]
    },
    {
      lamPrev := 10316000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 47 / 2000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000],
        ds := [1959 / 10000000, 20127 / 10000000, 32533 / 10000000, 21689 / 5000000, 60743 / 10000000, 41517 / 5000000, 28377 / 2500000, 155421 / 10000000, 1347 / 62500],
        B' := 8592 / 25,
        cert := { m := 687, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 684, r := 0, t := 1 }),
        ((2, 10), .pdd (427 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 11), .pdd (23 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((3, 8), .pdd (843 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 9), .pdd (221 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (957 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((4, 7), .pdd (181 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (183 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .pdd (96 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 10), .dmax { m := 684, r := 0, t := 1 }),
        ((5, 6), .pdd (184 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (367 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (37) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .dmax { m := 684, r := 0, t := 1 }),
        ((6, 5), .pdd (719 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 6), .pdd (139 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 7), .pdd (346 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 8), .pdd (699 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 4), .pdd (230) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 5), .pdd (204) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 6), .pdd (197) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 3), .pdd (515) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 4), .pdd (341) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 5), .pdd (303) { m := 696, r := 0, t := 1 } 348 0 0 1)
      ]
    },
    {
      lamPrev := 548250000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8303 / 1000000, 227 / 20000, 7771 / 500000, 1347 / 62500],
        B' := 33679 / 100,
        cert := { m := 673, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (11 / 5) { m := 687, r := 0, t := 1 } 344 0 0 1),
        ((1, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 684, r := 0, t := 1 }),
        ((2, 9), .pdd (503 / 100) { m := 687, r := 0, t := 1 } 344 0 0 1),
        ((2, 10), .pdd (133 / 25) { m := 687, r := 0, t := 1 } 344 0 0 1),
        ((2, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 684, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_m3_i0_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_mid3_fourteen_W_P (some B_mid2_fourteen_W_P) caps_14_w7_1 chain_14_P_m3_i0_r4 = true := by
  decide +kernel

def chain_14_P_m3_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 1973,
  Dcell := 7605,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 19809 / 50,
    cert := { m := 792, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 51 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 17 / 200, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 20717 / 10000000, 16977 / 5000000, 45273 / 10000000, 15091 / 2500000, 40243 / 5000000, 21463 / 2000000],
        B' := 9174 / 25,
        cert := { m := 733, r := 23 / 25, t := 8 }
      },
      closures := [
        ((2, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((3, 9), .pdd (401 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (489 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((4, 8), .pdd (303 / 50) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .pdd (192 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 10), .pdd (234 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (234 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (25 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .pdd (159 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 6), .pdd (121 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 7), .pdd (163 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 8), .pdd (109 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 5), .pdd (31 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 6), .pdd (111 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 7), .pdd (299 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 5), .pdd (327 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 6), .pdd (467 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1)
      ]
    },
    {
      lamPrev := 11537000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 47 / 2000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000],
        ds := [1959 / 10000000, 20127 / 10000000, 32533 / 10000000, 21689 / 5000000, 60743 / 10000000, 41517 / 5000000, 28377 / 2500000, 155421 / 10000000],
        B' := 33673 / 100,
        cert := { m := 673, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 684, r := 0, t := 1 }),
        ((2, 10), .pdd (411 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 11), .pdd (443 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((3, 8), .pdd (769 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 9), .pdd (423 / 50) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (46 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((4, 7), .pdd (15) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (167 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .pdd (92 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 10), .dmax { m := 684, r := 0, t := 1 }),
        ((5, 6), .pdd (143 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (303 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (169 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .dmax { m := 684, r := 0, t := 1 }),
        ((6, 5), .pdd (266 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 6), .pdd (541 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 7), .pdd (286 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 8), .pdd (637 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 5), .pdd (933 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 6), .pdd (947 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 7), .pdd (100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 4), .pdd (158) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 5), .pdd (151) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 6), .pdd (153) { m := 696, r := 0, t := 1 } 348 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_m3_i0_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_mid3_fourteen_W_P (some B_mid2_fourteen_W_P) caps_14_w7_1 chain_14_P_m3_i0_r5 = true := by
  decide +kernel

def chain_14_P_m3_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000],
    B' := 19181 / 50,
    cert := { m := 767, r := 6 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 93567000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 31 / 1000, 99 / 2000, 63 / 1000, 77 / 1000, 377 / 4000],
        ds := [453 / 5000000, 10651 / 10000000, 26877 / 10000000, 12083 / 2500000, 64443 / 10000000, 21481 / 2500000, 2363 / 200000],
        B' := 8426 / 25,
        cert := { m := 674, r := 2 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (69 / 20) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((3, 9), .pdd (142 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (131 / 20) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((4, 7), .pdd (177 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (867 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .pdd (103 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 10), .dmax { m := 684, r := 0, t := 1 }),
        ((5, 6), .pdd (111 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (143 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (35 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .pdd (207 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 5), .pdd (78 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 6), .pdd (43 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 7), .pdd (138 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 8), .pdd (169 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 5), .pdd (134 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 6), .pdd (184 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((7, 7), .pdd (473 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_m3_i0_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_mid3_fourteen_W_P (some B_mid2_fourteen_W_P) caps_14_w7_1 chain_14_P_m3_i0_r6 = true := by
  decide +kernel

def chain_14_P_m3_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000],
    B' := 9187 / 25,
    cert := { m := 734, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 6944600000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000],
        ds := [1959 / 10000000, 1127 / 500000, 15127 / 5000000, 8649 / 2000000, 60743 / 10000000, 41517 / 5000000],
        B' := 6319 / 20,
        cert := { m := 631, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 684, r := 0, t := 1 }),
        ((2, 9), .pdd (407 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 10), .pdd (219 / 50) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((3, 8), .pdd (871 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 9), .pdd (189 / 20) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (51 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((4, 7), .pdd (173 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (189 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .pdd (41 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 10), .dmax { m := 684, r := 0, t := 1 }),
        ((5, 6), .pdd (158 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (349 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (383 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .dmax { m := 684, r := 0, t := 1 }),
        ((6, 5), .pdd (267 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 6), .pdd (298 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 7), .pdd (66) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 8), .pdd (361 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_m3_i0_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_mid3_fourteen_W_P (some B_mid2_fourteen_W_P) caps_14_w7_1 chain_14_P_m3_i0_r7 = true := by
  decide +kernel

def chain_14_P_m3_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000],
    B' := 35267 / 100,
    cert := { m := 705, r := 17 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 617180000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000, 3037 / 500000],
        B' := 7516 / 25,
        cert := { m := 601, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (311 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((1, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 684, r := 0, t := 1 }),
        ((2, 9), .pdd (31 / 4) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 10), .pdd (391 / 50) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((3, 8), .pdd (18) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 9), .pdd (18) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .dmax { m := 684, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((4, 7), .pdd (198 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (391 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .dmax { m := 684, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 684, r := 0, t := 1 }),
        ((5, 6), .pdd (831 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (801 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (791 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .dmax { m := 684, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_m3_i0_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_mid3_fourteen_W_P (some B_mid2_fourteen_W_P) caps_14_w7_1 chain_14_P_m3_i0_r8 = true := by
  decide +kernel

def chain_14_P_m3_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000],
    B' := 8802 / 25,
    cert := { m := 704, r := 4 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 414600000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000],
        B' := 30751 / 100,
        cert := { m := 615, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (84 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((1, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 684, r := 0, t := 1 }),
        ((2, 9), .pdd (213 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 10), .pdd (17 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 684, r := 0, t := 1 }),
        ((3, 8), .pdd (20) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 9), .pdd (99 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .dmax { m := 684, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 684, r := 0, t := 1 }),
        ((4, 7), .pdd (224 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (87 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .dmax { m := 684, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 684, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_m3_i0_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_mid3_fourteen_W_P (some B_mid2_fourteen_W_P) caps_14_w7_1 chain_14_P_m3_i0_r9 = true := by
  decide +kernel

private def Wlo_14_P_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_14_P_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 7

private def capsOf_14_P_m3 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_14_w7_1

private def chainOf_14_P_m3 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_14_P_m3_i0_r3
  | _, 1 => chain_14_P_m3_i0_r4
  | _, 2 => chain_14_P_m3_i0_r5
  | _, 3 => chain_14_P_m3_i0_r6
  | _, 4 => chain_14_P_m3_i0_r7
  | _, 5 => chain_14_P_m3_i0_r8
  | _, _ => chain_14_P_m3_i0_r9

private def ivList_14_P_m3 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_fourteen_W_P_m3
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fourteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 14 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid3_fourteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_fourteen_W_P primes_fourteen_W_P
    340 8 62 1000 modulus_fourteen_W_P primes_fourteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_P.toFinset, q) = NQ_fourteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_P_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 14) (M := 128)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_fourteen_W_P) (Q := primes_fourteen_W_P.toFinset) (facs := facsBase14)
    (tab := GcdShiftGen.dmaxTable 14) (Mn := StagedCellsLow.sharpM_14)
    (B_mid := B_mid3_fourteen_W_P) (B_prior := (some B_mid2_fourteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_14_ok hdvd GcdShiftGen.checkDmaxTable_14_ok sharpM_14_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_fourteen_W_P_m2 hprev hprime_divs v hv hprim)
    ivList_14_P_m3 Wlo_14_P_m3 Whi_14_P_m3 capsOf_14_P_m3 (fun _ => Fin 7) chainOf_14_P_m3
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_14_P_m3], by norm_num [Wlo_14_P_m3]; linarith, by norm_num [Whi_14_P_m3]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (3 : ℝ) ≤ rieszDelta 14 := by
      have h := rieszDelta_fourteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge3
      (n := 14) (r_hi := 9) (by omega) hδ
      scCap14 10604499373 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap14 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap14 r a ≤ (chainOf_14_P_m3 iv ⟨r - 3, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap14 3 a ≤ 45 := scCap14_P_rowCap_3 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap14 4 a ≤ 585 := scCap14_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap14 5 a ≤ 7605 := scCap14_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap14 6 a ≤ 98865 := scCap14_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap14 7 a ≤ 1285245 := scCap14_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap14 8 a ≤ 33046166 := scCap14_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap14 9 a ≤ 10604499373 := scCap14_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_14_P_m3 iv ⟨r - 3, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 3, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 14) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_14_P_m3 iv ⟨6, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_14_P_m3 iv ⟨6, by omega⟩).Dcell = 10604499373 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_14_P_m3 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_14_P_m3_i0_r3 from rfl]; dsimp only [chain_14_P_m3_i0_r3]
        exact MultiRankShapeCert.schurW (by omega) (3427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r3 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P_m3 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_14_P_m3_i0_r4 from rfl]; dsimp only [chain_14_P_m3_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2609 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P_m3 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_14_P_m3_i0_r5 from rfl]; dsimp only [chain_14_P_m3_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1973 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P_m3 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_14_P_m3_i0_r6 from rfl]; dsimp only [chain_14_P_m3_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P_m3 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_14_P_m3_i0_r7 from rfl]; dsimp only [chain_14_P_m3_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P_m3 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_14_P_m3_i0_r8 from rfl]; dsimp only [chain_14_P_m3_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P_m3 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_14_P_m3_i0_r9 from rfl]; dsimp only [chain_14_P_m3_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_14_w7_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_P_m3, caps_14_w7_1] using hRle) (by simpa [capsOf_14_P_m3, caps_14_w7_1] using hcap_ne) s hs
      simpa [Whi_14_P_m3] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_14_P_m3_i0_r3_ok
      · exact chain_14_P_m3_i0_r4_ok
      · exact chain_14_P_m3_i0_r5_ok
      · exact chain_14_P_m3_i0_r6_ok
      · exact chain_14_P_m3_i0_r7_ok
      · exact chain_14_P_m3_i0_r8_ok
      · exact chain_14_P_m3_i0_r9_ok

def caps_14_w15_4_pairs : List (ℕ × ℕ) :=
  [(1, 80), (99, 4000), (37, 1000), (99, 2000), (63, 1000), (39, 500), (191, 2000), (461, 4000), (277, 2000), (133, 800), (161, 800), (249, 1000), (0, 1)]
def caps_14_w15_4 : List ℚ := ratCapsToList caps_14_w15_4_pairs
theorem caps_14_w15_4_ok : checkRatCapsNat 14 128 15 4 caps_14_w15_4_pairs = true := by
  decide +kernel

def chain_14_P_i0_r3 : WIntervalChainRat := {
  r := 3,
  X := 352800 / 3427,
  Dcell := 45,
  W_lo := 1 / 2,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000],
    B' := 40931 / 100,
    cert := { m := 818, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 8492800000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 43 / 2000, 17 / 500, 103 / 2000, 127 / 2000, 141 / 2000, 47 / 500, 1 / 10, 2 / 15],
        ds := [453 / 5000000, 33 / 100000, 357 / 250000, 27531 / 10000000, 9177 / 2500000, 3059 / 625000, 65259 / 10000000, 21753 / 2500000, 7251 / 625000, 7777 / 250000],
        B' := 78921 / 200,
        cert := { m := 789, r := 21 / 100, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (44 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .pdd (231 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (51 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (141 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .pdd (183 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (23 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (173 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .pdd (479 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (68 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (233 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (703 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (317 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (109 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 5), .pdd (101 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 6), .pdd (169 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    },
    {
      lamPrev := 1039900000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 27 / 1000, 41 / 1000, 7 / 125, 141 / 2000, 47 / 500, 47 / 500, 51 / 400, 2 / 15],
        ds := [453 / 5000000, 2191 / 5000000, 23867 / 10000000, 8407 / 2500000, 22419 / 5000000, 7473 / 1250000, 2491 / 312500, 106283 / 10000000, 19159 / 1250000, 204363 / 10000000],
        B' := 76603 / 200,
        cert := { m := 766, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 9), .pdd (189 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (58 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 8), .pdd (149 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (96 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .pdd (118 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 6), .pdd (273 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (207 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (569 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .pdd (733 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (103 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (39 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (107 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 5), .pdd (419 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (739 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (56 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 4), .pdd (132 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 5), .pdd (119 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    },
    {
      lamPrev := 198540000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 4 / 125, 99 / 2000, 63 / 1000, 39 / 500, 47 / 500, 461 / 4000, 259 / 2000, 27 / 200],
        ds := [453 / 5000000, 10651 / 10000000, 26601 / 10000000, 35469 / 10000000, 11823 / 2500000, 3941 / 625000, 3363 / 400000, 112101 / 10000000, 149469 / 10000000, 199293 / 10000000],
        B' := 14981 / 40,
        cert := { m := 749, r := 1 / 20, t := 2 }
      },
      closures := [
        ((2, 11), .pdd (169 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (51 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (62 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (291 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (297 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (19 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (463 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .pdd (136 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 6), .pdd (437 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (601 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (769 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .pdd (234 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 5), .pdd (133 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (409 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (113 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (72 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 4), .pdd (39 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 5), .pdd (72 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 6), .pdd (221 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 4), .pdd (139 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 5), .pdd (51 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((10, 3), .pdd (121 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((10, 4), .pdd (301 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    },
    {
      lamPrev := 59036000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 19 / 1000, 37 / 1000, 99 / 2000, 63 / 1000, 39 / 500, 191 / 2000, 461 / 4000, 277 / 2000, 133 / 800],
        ds := [453 / 5000000, 13531 / 10000000, 351 / 100000, 46801 / 10000000, 31201 / 5000000, 84591 / 10000000, 121437 / 10000000, 6659 / 400000, 235963 / 10000000, 169119 / 5000000],
        B' := 35273 / 100,
        cert := { m := 705, r := 23 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (87 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 11), .pdd (41 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (127 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (74 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (337 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((7, 4), .pdd (52 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 5), .pdd (33 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (229 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (147 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 3), .pdd (121 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 4), .pdd (118 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 5), .pdd (187 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((10, 3), .pdd (157 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((10, 4), .pdd (61 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    },
    {
      lamPrev := 2623700000000000000000000,
      nextRow := {
        Rs := [1 / 100, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 39 / 500, 191 / 2000, 461 / 4000, 277 / 2000, 133 / 800],
        ds := [3999 / 10000000, 41 / 20000, 15127 / 5000000, 8649 / 2000000, 60743 / 10000000, 84591 / 10000000, 121437 / 10000000, 6659 / 400000, 235963 / 10000000, 169119 / 5000000],
        B' := 34121 / 100,
        cert := { m := 682, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (159 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((1, 13), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 9), .pdd (149 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 10), .pdd (311 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 506060000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 39 / 500, 191 / 2000, 461 / 4000, 277 / 2000, 133 / 800],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8459 / 1000000, 12143 / 1000000, 16647 / 1000000, 5899 / 250000, 33823 / 1000000],
        B' := 67783 / 200,
        cert := { m := 677, r := 83 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (89 / 50) { m := 682, r := 0, t := 1 } 342 0 0 1),
        ((1, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 679, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i0_r3_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w15_4 chain_14_P_i0_r3 = true := by
  decide +kernel

def chain_14_P_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 4586400 / 2609,
  Dcell := 585,
  W_lo := 1 / 2,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 10122 / 25,
    cert := { m := 809, r := 19 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 47 / 2000, 37 / 1000, 107 / 2000, 137 / 2000, 9 / 125, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 447 / 250000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000],
        B' := 77801 / 200,
        cert := { m := 778, r := 1 / 100, t := 2 }
      },
      closures := [
        ((3, 10), .pdd (39 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .pdd (127 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (41 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (289 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .pdd (99 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (247 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (367 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .pdd (517 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (273 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (229 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (339 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 5), .pdd (351 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (71 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (119 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 5), .pdd (123 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 6), .pdd (199 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    },
    {
      lamPrev := 355550000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 7 / 500, 31 / 1000, 91 / 2000, 63 / 1000, 37 / 500, 47 / 500, 209 / 2000, 259 / 2000],
        ds := [453 / 5000000, 1733 / 2500000, 7649 / 2500000, 41311 / 10000000, 27541 / 5000000, 73443 / 10000000, 24481 / 2500000, 65283 / 5000000, 29247 / 1250000],
        B' := 72107 / 200,
        cert := { m := 721, r := 7 / 100, t := 2 }
      },
      closures := [
        ((2, 11), .pdd (42 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 9), .pdd (197 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (127 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (229 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (307 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (401 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .pdd (517 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 6), .pdd (14 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (411 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (138 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .pdd (36 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 5), .pdd (349 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (587 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (861 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (23 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 5), .pdd (111 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (933 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (137 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 4), .pdd (132 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 5), .pdd (111 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 6), .pdd (187 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 4), .pdd (713 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 5), .pdd (15) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    },
    {
      lamPrev := 6089600000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 39 / 500, 191 / 2000, 461 / 4000, 277 / 2000],
        ds := [1959 / 10000000, 1127 / 500000, 15127 / 5000000, 8649 / 2000000, 60743 / 10000000, 84591 / 10000000, 121437 / 10000000, 6659 / 400000, 235963 / 10000000],
        B' := 3417 / 10,
        cert := { m := 683, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 9), .pdd (107 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 10), .pdd (123 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 11), .pdd (279 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (109 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (124 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (143 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (211 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (237 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (54 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .dmax { m := 679, r := 0, t := 1 }),
        ((6, 5), .pdd (229 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (138 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (32) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (359 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 4), .pdd (153 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 5), .pdd (196 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (236 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (273 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 4), .pdd (97 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 5), .pdd (62) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 6), .pdd (374 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 3), .pdd (257 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 4), .pdd (697 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 5), .pdd (891 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    },
    {
      lamPrev := 413130000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 39 / 500, 191 / 2000, 461 / 4000, 277 / 2000],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8459 / 1000000, 12143 / 1000000, 16647 / 1000000, 5899 / 250000],
        B' := 33507 / 100,
        cert := { m := 670, r := 7 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (193 / 100) { m := 683, r := 0, t := 1 } 342 0 0 1),
        ((1, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 679, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i0_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w15_4 chain_14_P_i0_r4 = true := by
  decide +kernel

def chain_14_P_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 1973,
  Dcell := 7605,
  W_lo := 1 / 2,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 15847 / 40,
    cert := { m := 792, r := 7 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 53 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 177 / 2000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 22797 / 10000000, 16869 / 5000000, 8997 / 2000000, 59981 / 10000000, 3199 / 400000, 53317 / 5000000],
        B' := 73303 / 200,
        cert := { m := 733, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 9), .pdd (187 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (247 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 8), .pdd (267 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (187 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .pdd (123 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (181 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (138 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .pdd (193 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (39 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (63 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (961 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 5), .pdd (349 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (13 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (21 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 5), .pdd (811 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 6), .pdd (151 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    },
    {
      lamPrev := 10824000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 47 / 2000, 37 / 1000, 99 / 2000, 63 / 1000, 39 / 500, 191 / 2000, 461 / 4000],
        ds := [1959 / 10000000, 20127 / 10000000, 32533 / 10000000, 21689 / 5000000, 60743 / 10000000, 84591 / 10000000, 121437 / 10000000, 6659 / 400000],
        B' := 67129 / 200,
        cert := { m := 671, r := 29 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 10), .pdd (219 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 11), .pdd (63 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (69 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (209 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (491 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (593 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (751 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (909 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .dmax { m := 679, r := 0, t := 1 }),
        ((5, 6), .pdd (19 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (12) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (76 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .dmax { m := 679, r := 0, t := 1 }),
        ((6, 5), .pdd (27 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (89 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (45 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (142 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 4), .pdd (79 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 5), .pdd (231 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (152 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (192 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 4), .pdd (251 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 5), .pdd (73 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 6), .pdd (481 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i0_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w15_4 chain_14_P_i0_r5 = true := by
  decide +kernel

def chain_14_P_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 1 / 2,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000],
    B' := 19181 / 50,
    cert := { m := 767, r := 6 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 93567000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 4 / 125, 99 / 2000, 63 / 1000, 39 / 500, 47 / 500],
        ds := [453 / 5000000, 10651 / 10000000, 29397 / 10000000, 9641 / 2000000, 32137 / 5000000, 85699 / 10000000, 57133 / 5000000],
        B' := 67341 / 200,
        cert := { m := 673, r := 41 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (193 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (41 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (267 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (333 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (137 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (191 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (499 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .dmax { m := 679, r := 0, t := 1 }),
        ((5, 6), .pdd (18 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (553 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (193 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .pdd (101 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 5), .pdd (377 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (337 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (52 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (29 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 5), .pdd (669 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (12) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (92 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i0_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w15_4 chain_14_P_i0_r6 = true := by
  decide +kernel

def chain_14_P_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 1 / 2,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000],
    B' := 9187 / 25,
    cert := { m := 734, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 6944600000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 39 / 500],
        ds := [1959 / 10000000, 1127 / 500000, 15127 / 5000000, 8649 / 2000000, 60743 / 10000000, 84591 / 10000000],
        B' := 15791 / 50,
        cert := { m := 631, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 9), .pdd (99 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 10), .pdd (23 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 11), .pdd (131 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (96 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (23 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (267 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (669 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (417 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (999 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .dmax { m := 679, r := 0, t := 1 }),
        ((5, 6), .pdd (51 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (27 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (169 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .dmax { m := 679, r := 0, t := 1 }),
        ((6, 5), .pdd (66 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (191 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (253 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (158 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i0_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w15_4 chain_14_P_i0_r7 = true := by
  decide +kernel

def chain_14_P_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 1 / 2,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000],
    B' := 70533 / 200,
    cert := { m := 705, r := 33 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 617180000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000, 3037 / 500000],
        B' := 60127 / 200,
        cert := { m := 601, r := 27 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (87 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((1, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 9), .pdd (377 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 10), .pdd (411 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (793 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (219 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (153 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (86 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 679, r := 0, t := 1 }),
        ((5, 6), .pdd (269 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (31) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (349 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .dmax { m := 679, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i0_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w15_4 chain_14_P_i0_r8 = true := by
  decide +kernel

def chain_14_P_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 1 / 2,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000],
    B' := 14083 / 40,
    cert := { m := 704, r := 3 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 414600000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000],
        B' := 61501 / 200,
        cert := { m := 615, r := 1 / 100, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (47 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((1, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 9), .pdd (83 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 10), .pdd (112 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (883 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (963 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (173 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (96 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 679, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i0_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w15_4 chain_14_P_i0_r9 = true := by
  decide +kernel

def chain_14_P_i1_r3 : WIntervalChainRat := {
  r := 3,
  X := 235200 / 13651,
  Dcell := 45,
  W_lo := 15 / 4,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000],
    B' := 79359 / 200,
    cert := { m := 793, r := 59 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 8492800000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 43 / 2000, 17 / 500, 103 / 2000, 127 / 2000, 141 / 2000, 47 / 500, 1 / 10, 2 / 15],
        ds := [453 / 5000000, 33 / 100000, 357 / 250000, 27531 / 10000000, 9177 / 2500000, 3059 / 625000, 65259 / 10000000, 21753 / 2500000, 7251 / 625000, 7777 / 250000],
        B' := 76419 / 200,
        cert := { m := 764, r := 19 / 100, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (44 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .pdd (231 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (51 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (141 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .pdd (183 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (23 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (173 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .pdd (479 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (68 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (233 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (703 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (317 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (109 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 5), .pdd (101 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 6), .pdd (169 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    },
    {
      lamPrev := 1039900000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 27 / 1000, 41 / 1000, 7 / 125, 141 / 2000, 377 / 4000, 47 / 500, 51 / 400, 2 / 15],
        ds := [453 / 5000000, 2191 / 5000000, 23867 / 10000000, 8407 / 2500000, 22419 / 5000000, 7473 / 1250000, 2491 / 312500, 106283 / 10000000, 19159 / 1250000, 204363 / 10000000],
        B' := 741 / 2,
        cert := { m := 741, r := 0, t := 1 }
      },
      closures := [
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 9), .pdd (189 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (58 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 8), .pdd (149 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (96 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .pdd (118 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 6), .pdd (273 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (207 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (569 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .pdd (733 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (103 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (39 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (107 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 5), .pdd (417 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (367 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (111 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 4), .pdd (132 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 5), .pdd (119 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    },
    {
      lamPrev := 198540000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 4 / 125, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 27 / 200],
        ds := [453 / 5000000, 10651 / 10000000, 26601 / 10000000, 35469 / 10000000, 11823 / 2500000, 3941 / 625000, 3363 / 400000, 112101 / 10000000, 149469 / 10000000, 199293 / 10000000],
        B' := 72403 / 200,
        cert := { m := 724, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 11), .pdd (169 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (51 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (62 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (291 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (297 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (19 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (463 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .pdd (136 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 6), .pdd (437 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (601 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (769 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .pdd (234 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 5), .pdd (107 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (206 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (113 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (29 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 4), .pdd (33 / 4) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 5), .pdd (76 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 6), .pdd (117 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 4), .pdd (139 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 5), .pdd (51 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((10, 3), .pdd (121 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((10, 4), .pdd (301 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    },
    {
      lamPrev := 59036000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 19 / 1000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000, 129 / 800],
        ds := [453 / 5000000, 13531 / 10000000, 17537 / 5000000, 23383 / 5000000, 12471 / 2000000, 83141 / 10000000, 28377 / 2500000, 155421 / 10000000, 1347 / 62500, 2451 / 78125],
        B' := 34247 / 100,
        cert := { m := 684, r := 47 / 50, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (87 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 11), .pdd (41 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (127 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (74 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (337 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((9, 3), .pdd (66 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 4), .pdd (257 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 5), .pdd (204 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((10, 3), .pdd (87 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((10, 4), .pdd (34) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    },
    {
      lamPrev := 3618900000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000, 129 / 800],
        ds := [2889 / 10000000, 2161 / 1000000, 15127 / 5000000, 8649 / 2000000, 60743 / 10000000, 41517 / 5000000, 28377 / 2500000, 155421 / 10000000, 1347 / 62500, 2451 / 78125],
        B' := 6657 / 20,
        cert := { m := 665, r := 7 / 10, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (157 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((1, 13), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 9), .pdd (273 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 10), .pdd (287 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i1_r3_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_1 chain_14_P_i1_r3 = true := by
  decide +kernel

def chain_14_P_i1_r4 : WIntervalChainRat := {
  r := 4,
  X := 254800 / 569,
  Dcell := 585,
  W_lo := 15 / 4,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 79061 / 200,
    cert := { m := 790, r := 61 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 47 / 2000, 37 / 1000, 107 / 2000, 137 / 2000, 9 / 125, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 447 / 250000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000],
        B' := 37943 / 100,
        cert := { m := 758, r := 43 / 50, t := 6 }
      },
      closures := [
        ((3, 10), .pdd (39 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .pdd (127 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (41 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (289 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .pdd (99 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (247 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (367 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .pdd (517 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (273 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (229 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (339 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 5), .pdd (351 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (71 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (119 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 5), .pdd (123 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 6), .pdd (199 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    },
    {
      lamPrev := 355550000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 7 / 500, 31 / 1000, 91 / 2000, 63 / 1000, 37 / 500, 377 / 4000, 209 / 2000, 259 / 2000],
        ds := [453 / 5000000, 1733 / 2500000, 7649 / 2500000, 41311 / 10000000, 27541 / 5000000, 73443 / 10000000, 24481 / 2500000, 65283 / 5000000, 29247 / 1250000],
        B' := 8774 / 25,
        cert := { m := 701, r := 23 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (42 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 9), .pdd (197 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (127 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (229 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (307 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (401 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .pdd (517 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 6), .pdd (14 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (411 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (138 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .pdd (36 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 5), .pdd (349 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (587 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (861 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (23 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 5), .pdd (551 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (927 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (68 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 4), .pdd (132 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 5), .pdd (111 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 6), .pdd (187 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 4), .pdd (713 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 5), .pdd (15) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    },
    {
      lamPrev := 6089600000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000],
        ds := [1959 / 10000000, 1127 / 500000, 15127 / 5000000, 8649 / 2000000, 60743 / 10000000, 41517 / 5000000, 28377 / 2500000, 155421 / 10000000, 1347 / 62500],
        B' := 66769 / 200,
        cert := { m := 667, r := 69 / 100, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 9), .pdd (107 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 10), .pdd (123 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 11), .pdd (279 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (109 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (124 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (143 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (211 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (237 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (54 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .dmax { m := 679, r := 0, t := 1 }),
        ((6, 5), .pdd (231 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (139 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (161 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (181 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 4), .pdd (256 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 5), .pdd (131 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 6), .pdd (79) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 3), .pdd (56) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 4), .pdd (76) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((9, 5), .pdd (971 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i1_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_1 chain_14_P_i1_r4 = true := by
  decide +kernel

def chain_14_P_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 5123,
  Dcell := 7605,
  W_lo := 15 / 4,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 77899 / 200,
    cert := { m := 778, r := 99 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 53 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 177 / 2000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 22797 / 10000000, 16869 / 5000000, 8997 / 2000000, 59981 / 10000000, 3199 / 400000, 53317 / 5000000],
        B' := 71967 / 200,
        cert := { m := 719, r := 67 / 100, t := 6 }
      },
      closures := [
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 9), .pdd (187 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (247 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 8), .pdd (267 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (187 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .pdd (123 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (181 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (138 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .pdd (193 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (39 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (63 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (961 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 5), .pdd (349 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (13 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (21 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 5), .pdd (811 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 6), .pdd (151 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    },
    {
      lamPrev := 10824000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 47 / 2000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000],
        ds := [1959 / 10000000, 20127 / 10000000, 32533 / 10000000, 21689 / 5000000, 60743 / 10000000, 41517 / 5000000, 28377 / 2500000, 155421 / 10000000],
        B' := 6601 / 20,
        cert := { m := 660, r := 1 / 10, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 10), .pdd (219 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 11), .pdd (63 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (69 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (209 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (491 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (593 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (751 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (909 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .dmax { m := 679, r := 0, t := 1 }),
        ((5, 6), .pdd (19 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (12) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (76 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .dmax { m := 679, r := 0, t := 1 }),
        ((6, 5), .pdd (68 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (179 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (113 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (143 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 5), .pdd (119 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (157 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (198 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 4), .pdd (53 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 5), .pdd (193 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((8, 6), .pdd (509 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i1_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_1 chain_14_P_i1_r5 = true := by
  decide +kernel

def chain_14_P_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 968877000 / 3203,
  Dcell := 98865,
  W_lo := 15 / 4,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000],
    B' := 75957 / 200,
    cert := { m := 759, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 93567000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 4 / 125, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000],
        ds := [453 / 5000000, 10651 / 10000000, 29397 / 10000000, 3031 / 625000, 32331 / 5000000, 10777 / 1250000, 22991 / 2000000],
        B' := 3327 / 10,
        cert := { m := 665, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (193 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (41 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (267 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (333 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (137 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (191 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (499 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .dmax { m := 679, r := 0, t := 1 }),
        ((5, 6), .pdd (18 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (553 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (193 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .pdd (101 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 5), .pdd (379 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (679 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (52 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (73 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 5), .pdd (133 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 6), .pdd (119 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((7, 7), .pdd (183 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i1_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_1 chain_14_P_i1_r6 = true := by
  decide +kernel

def chain_14_P_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 14394744000 / 1831,
  Dcell := 1285245,
  W_lo := 15 / 4,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000],
    B' := 36643 / 100,
    cert := { m := 732, r := 43 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 6944600000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000],
        ds := [1959 / 10000000, 1127 / 500000, 15127 / 5000000, 8649 / 2000000, 60743 / 10000000, 41517 / 5000000],
        B' := 3149 / 10,
        cert := { m := 629, r := 4 / 5, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 9), .pdd (99 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 10), .pdd (23 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 11), .pdd (131 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (96 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (23 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .pdd (267 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (669 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (417 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .pdd (999 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 10), .dmax { m := 679, r := 0, t := 1 }),
        ((5, 6), .pdd (51 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (27 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (169 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .dmax { m := 679, r := 0, t := 1 }),
        ((6, 5), .pdd (66 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 6), .pdd (96 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 7), .pdd (51 / 2) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((6, 8), .pdd (159 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i1_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_1 chain_14_P_i1_r7 = true := by
  decide +kernel

def chain_14_P_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 15 / 4,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000],
    B' := 70533 / 200,
    cert := { m := 705, r := 33 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 617180000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000, 3037 / 500000],
        B' := 60127 / 200,
        cert := { m := 601, r := 27 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (87 / 50) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((1, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 9), .pdd (377 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 10), .pdd (411 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (793 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (219 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (153 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (86 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 679, r := 0, t := 1 }),
        ((5, 6), .pdd (269 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 7), .pdd (31) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 8), .pdd (349 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((5, 9), .dmax { m := 679, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i1_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_1 chain_14_P_i1_r8 = true := by
  decide +kernel

def chain_14_P_i1_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 15 / 4,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000],
    B' := 14083 / 40,
    cert := { m := 704, r := 3 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 414600000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000],
        B' := 61501 / 200,
        cert := { m := 615, r := 1 / 100, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (47 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((1, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 9), .pdd (83 / 20) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 10), .pdd (112 / 25) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((2, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 8), .pdd (883 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 9), .pdd (963 / 100) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((3, 10), .dmax { m := 679, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 7), .pdd (173 / 10) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 8), .pdd (96 / 5) { m := 684, r := 0, t := 1 } 342 0 0 1),
        ((4, 9), .dmax { m := 679, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 679, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i1_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_1 chain_14_P_i1_r9 = true := by
  decide +kernel

private def Wlo_14_P (iv : Fin 2) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | _ => 15 / 4

private def Whi_14_P (iv : Fin 2) : ℚ :=
  match iv.1 with
  | 0 => 15 / 4
  | _ => 7

private def capsOf_14_P (iv : Fin 2) : List ℚ :=
  match iv.1 with
  | 0 => caps_14_w15_4
  | _ => caps_14_w7_1

private def chainOf_14_P (iv : Fin 2) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | 0, 0 => chain_14_P_i0_r3
  | 0, 1 => chain_14_P_i0_r4
  | 0, 2 => chain_14_P_i0_r5
  | 0, 3 => chain_14_P_i0_r6
  | 0, 4 => chain_14_P_i0_r7
  | 0, 5 => chain_14_P_i0_r8
  | 0, _ => chain_14_P_i0_r9
  | _, 0 => chain_14_P_i1_r3
  | _, 1 => chain_14_P_i1_r4
  | _, 2 => chain_14_P_i1_r5
  | _, 3 => chain_14_P_i1_r6
  | _, 4 => chain_14_P_i1_r7
  | _, 5 => chain_14_P_i1_r8
  | _, _ => chain_14_P_i1_r9

private def ivList_14_P : List (Fin 2) := List.finRange 2

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = 14` (`k = 15`):**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_fourteen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fourteen_W_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 14 ((1 : ℝ) / (14 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_fourteen_W_P primes_fourteen_W_P
    340 8 62 1000 modulus_fourteen_W_P primes_fourteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_P.toFinset, q) = NQ_fourteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_P_eq.symm)
  have hlog_ge : (B_tgt_fourteen_W_P : ℝ) ≤ Real.log ((360360 * NQ_fourteen_W_P : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v →
      360360 * NQ_fourteen_W_P ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 14) (M := 128)
    (by omega) hprev
    (D := 360360) (N_Q := NQ_fourteen_W_P) (Q := primes_fourteen_W_P.toFinset) (facs := facsBase14)
    (tab := GcdShiftGen.dmaxTable 14) (Mn := StagedCellsLow.sharpM_14)
    (B_tgt := B_tgt_fourteen_W_P) (B_prior := (some B_mid3_fourteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_14_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_fourteen_W_P_m3 hprev hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_14_ok sharpM_14_bound_staged
    ivList_14_P Wlo_14_P Whi_14_P capsOf_14_P (fun _ => Fin 7) chainOf_14_P
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (15 / 4 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_14_P], by norm_num [Wlo_14_P]; linarith, by norm_num [Whi_14_P]; linarith⟩
    · push Not at h0
      exact ⟨⟨1, by omega⟩, by simp [ivList_14_P], by norm_num [Wlo_14_P]; linarith, by norm_num [Whi_14_P]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk <;> interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
    have hδ : (3 : ℝ) ≤ rieszDelta 14 := by
      have h := rieszDelta_fourteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge3
      (n := 14) (r_hi := 9) (by omega) hδ
      scCap14 10604499373 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap14 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap14 r a ≤ (chainOf_14_P iv ⟨r - 3, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap14 3 a ≤ 45 := scCap14_P_rowCap_3 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap14 4 a ≤ 585 := scCap14_P_rowCap_4 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap14 5 a ≤ 7605 := scCap14_P_rowCap_5 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap14 6 a ≤ 98865 := scCap14_P_rowCap_6 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap14 7 a ≤ 1285245 := scCap14_P_rowCap_7 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap14 8 a ≤ 33046166 := scCap14_P_rowCap_8 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap14 9 a ≤ 10604499373 := scCap14_P_rowCap_9 a hra ha_le
          interval_cases ivk <;> exact hrow
      have hr_eq : (chainOf_14_P iv ⟨r - 3, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> interval_cases ivk <;> rfl
      refine ⟨⟨r - 3, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 14) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_14_P iv ⟨6, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      have hDc_eq : (chainOf_14_P iv ⟨6, by omega⟩).Dcell = 10604499373 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_14_P ⟨0, hiv⟩ ⟨0, hck⟩ = chain_14_P_i0_r3 from rfl]; dsimp only [chain_14_P_i0_r3]
        exact MultiRankShapeCert.schurW (by omega) (3427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r3 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨0, hiv⟩ ⟨1, hck⟩ = chain_14_P_i0_r4 from rfl]; dsimp only [chain_14_P_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2609 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨0, hiv⟩ ⟨2, hck⟩ = chain_14_P_i0_r5 from rfl]; dsimp only [chain_14_P_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1973 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨0, hiv⟩ ⟨3, hck⟩ = chain_14_P_i0_r6 from rfl]; dsimp only [chain_14_P_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨0, hiv⟩ ⟨4, hck⟩ = chain_14_P_i0_r7 from rfl]; dsimp only [chain_14_P_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨0, hiv⟩ ⟨5, hck⟩ = chain_14_P_i0_r8 from rfl]; dsimp only [chain_14_P_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨0, hiv⟩ ⟨6, hck⟩ = chain_14_P_i0_r9 from rfl]; dsimp only [chain_14_P_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_14_P ⟨1, hiv⟩ ⟨0, hck⟩ = chain_14_P_i1_r3 from rfl]; dsimp only [chain_14_P_i1_r3]
        exact MultiRankShapeCert.directW (by omega) (40953 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r3_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨1, hiv⟩ ⟨1, hck⟩ = chain_14_P_i1_r4 from rfl]; dsimp only [chain_14_P_i1_r4]
        exact MultiRankShapeCert.directW (by omega) (5121 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r4_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨1, hiv⟩ ⟨2, hck⟩ = chain_14_P_i1_r5 from rfl]; dsimp only [chain_14_P_i1_r5]
        exact MultiRankShapeCert.directW (by omega) (5123 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r5_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨1, hiv⟩ ⟨3, hck⟩ = chain_14_P_i1_r6 from rfl]; dsimp only [chain_14_P_i1_r6]
        exact MultiRankShapeCert.directW (by omega) (6406 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r6_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨1, hiv⟩ ⟨4, hck⟩ = chain_14_P_i1_r7 from rfl]; dsimp only [chain_14_P_i1_r7]
        exact MultiRankShapeCert.directW (by omega) (12817 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r7_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨1, hiv⟩ ⟨5, hck⟩ = chain_14_P_i1_r8 from rfl]; dsimp only [chain_14_P_i1_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨1, hiv⟩ ⟨6, hck⟩ = chain_14_P_i1_r9 from rfl]; dsimp only [chain_14_P_i1_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_14_w15_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_P, caps_14_w15_4] using hRle) (by simpa [capsOf_14_P, caps_14_w15_4] using hcap_ne) s hs
      simpa [Whi_14_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_14_w7_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_P, caps_14_w7_1] using hRle) (by simpa [capsOf_14_P, caps_14_w7_1] using hcap_ne) s hs
      simpa [Whi_14_P] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_14_P_i0_r3_ok
      · exact chain_14_P_i0_r4_ok
      · exact chain_14_P_i0_r5_ok
      · exact chain_14_P_i0_r6_ok
      · exact chain_14_P_i0_r7_ok
      · exact chain_14_P_i0_r8_ok
      · exact chain_14_P_i0_r9_ok
    · interval_cases ck
      · exact chain_14_P_i1_r3_ok
      · exact chain_14_P_i1_r4_ok
      · exact chain_14_P_i1_r5_ok
      · exact chain_14_P_i1_r6_ok
      · exact chain_14_P_i1_r7_ok
      · exact chain_14_P_i1_r8_ok
      · exact chain_14_P_i1_r9_ok

/-! ## §4  Track `G` (`GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14`, `55` primes, `B_tgt = 333.2000`) -/

/-- Combined Track `G` relation-rank partition for `n = 14` (`k = 15`):
merges `GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14` (for cells present in `GenumCapsLow.genumCaps14`,
automatically eliminating `maxg = 0` cells) with `RelationCaps*.rankR_det_le_scCap14` (for all other cells),
plus sharp odd-weight Hadamard overflow `≤ (13) ^ 9` for `R > 9`. -/
private def effCapG_14 (r a : ℕ) : ℕ :=
  match GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 r a with
  | some m => min (scCap14 r a) m
  | none => scCap14 r a

private theorem exists_dual_basis_genum_14
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14)
    {v : Fin 14 → ℕ} (hv : IsCounterexample v) :
    (∃ (r a : ℕ) (h : Fin r → Fin 14 → ℤ),
      3 ≤ r ∧ r ≤ 9 ∧ r + 1 ≤ a ∧ a ≤ 14 ∧ 0 < effCapG_14 r a ∧
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r, ∑ s : Fin 14, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (effCapG_14 r a : ℝ)) ∨
    (∃ (h : Fin 9 → Fin 14 → ℤ),
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin 9, ∑ s : Fin 14, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ ((10604499373 : ℕ) : ℝ)) := by
  classical
  have hv_inj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hδ_lo : (3 : ℝ) ≤ rieszDelta 14 := by
    have h := rieszDelta_fourteen_ge; push_cast at h; linarith
  have hδ_pos : 0 < rieszDelta 14 := by linarith
  obtain ⟨R, h_raw, _, hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ := exists_greedy_odd_basis v
  have hriesz_orig := riesz_odd_sub_even_gt_delta (by omega : 2 ≤ 14) hv.1 hv.2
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
        (rieszDelta 14 + (l1Weight h : ℝ)) / (2 : ℝ) ^ l1Weight h :=
      Finset.sum_nonneg fun h _ => div_nonneg (by positivity) (by positivity)
    linarith
  let U : Submodule ℚ (Fin 14 → ℚ) := Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k))
  let S : Finset (Fin 14) := Finset.univ.filter fun s : Fin 14 => ∃ k : Fin R, h_raw k s ≠ 0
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
  by_cases hlt : R < 3
  ·
      exact (no_greedy_odd_rank_le_two hR1 (by omega) (by omega) hv.1 hv_inj hδ_lo
        hriesz_orig hh_O hh_li hh_span).elim
  · by_cases hle : R ≤ 9
    · left
      let emb : Fin S.card ↪o Fin 14 := S.orderEmbOfFin rfl
      let v_sub : Fin S.card → ℕ := fun i => v (emb i)
      let h_sub : Fin R → Fin S.card → ℤ := fun k i => h_raw k (emb i)
      have hraw_zero_out : ∀ (k : Fin R) (s : Fin 14), s ∉ S → h_raw k s = 0 := by
        intro k s hs; by_contra hne; exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨k, hne⟩⟩)
      have hspan_zero_out : ∀ {x : Fin 14 → ℤ}, vecQ x ∈ U → ∀ s ∉ S, x s = 0 := by
        intro x hx s hs
        have hq : vecQ x s = 0 := by
          refine Submodule.span_induction (p := fun y _ => y s = 0) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨k, rfl⟩; simp [vecQ, hraw_zero_out k s hs]
          · simp
          · intro y₁ y₂ _ _ h1 h2; simp [h1, h2]
          · intro c y _ hy; simp [hy]
        exact Int.cast_eq_zero.mp hq
      have hO_zero_out : ∀ {x : Fin 14 → ℤ},
          x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) → ∀ s ∉ S, x s = 0 :=
        fun hx => hspan_zero_out (hh_span _ hx)
      have hext_restrict : ∀ {x : Fin 14 → ℤ}, (∀ s ∉ S, x s = 0) →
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
      have ha_le : S.card ≤ 14 := (Finset.card_le_univ S).trans (by simp)
      -- First obtain `scCap` bound via support restriction
      have hodd_sum_eq :
          ∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 14 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
          ∑ y ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 14 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y := by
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
            (rieszDelta 14 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y ≤
          ∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
            (rieszDelta 14 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
        let imgE := ((ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))).image (extendFromSupport S rfl)
        have hsubE : imgE ⊆ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨hext_mem_ter.mp hy.1, ?_, by rw [extendFromSupport_l1Weight]; exact hy.2.2⟩
          intro h0; apply hy.2.1; rw [← hrestrict_ext y, h0]; rfl
        have hEq_img :
            ∑ y ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 14 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y =
            ∑ x ∈ imgE, (rieszDelta 14 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
          rw [Finset.sum_image (fun y₁ _ y₂ _ h => by rw [← hrestrict_ext y₁, ← hrestrict_ext y₂, h])]
          exact Finset.sum_congr rfl fun y _ => by rw [extendFromSupport_l1Weight]
        rw [hEq_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubE fun x _ _ => div_nonneg (by positivity) (by positivity)
      have hriesz_sub :
          rieszDelta 14 <
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
              (rieszDelta 14 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 14 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by linarith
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
      obtain ⟨b_sc, hb_sc_li, hb_sc_v, _, hb_sc_det⟩ := rankR_det_le_scCap14 (by omega) (by omega) hRa ha_le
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
      have hsc_pos : 0 < scCap14 R S.card := by
        have hposR : (0 : ℝ) < (scCap14 R S.card : ℝ) :=
          lt_of_lt_of_le (gramMat_det_pos_of_linearIndependent hb_sc_li) hb_sc_det
        exact_mod_cast hposR
      -- Now combine with `GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 R S.card`!
      cases hopt : GenumCaps.cellMaxg? GenumCapsLow.genumCaps14 R S.card with
      | none =>
        refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
          by omega, hle, hRa, ha_le, by simpa [effCapG_14, hopt] using hsc_pos,
          hext_sc.1, hext_sc.2.1, ?_⟩
        simpa [effCapG_14, hopt] using hext_sc.2.2.2.1.trans_le hb_sc_det
      | some m_g =>
        have hmem := GenumCaps.mem_of_cellMaxg?_eq_some hopt
        have hsupp_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k)))).card = S.card :=
          congrArg Finset.card hS_eq_supp
        obtain ⟨hm_ne0, b_g, hb_g_li, hb_g_v, _, hb_g_det⟩ :=
          hgenum v hv.1 hv_inj hv.2 ⟨R, S.card, m_g⟩ hmem h_raw
            ⟨hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ hsupp_card
        have hm_pos : 0 < m_g := Nat.pos_of_ne_zero hm_ne0
        have heff_pos : 0 < effCapG_14 R S.card := by
          simp only [effCapG_14, hopt]; exact lt_min hsc_pos hm_pos
        by_cases hcmp : scCap14 R S.card ≤ m_g
        · refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
            by omega, hle, hRa, ha_le, heff_pos, hext_sc.1, hext_sc.2.1, ?_⟩
          have hmin : effCapG_14 R S.card = scCap14 R S.card := by
            simp [effCapG_14, hopt, Nat.min_eq_left hcmp]
          rw [hmin]; exact hext_sc.2.2.2.1.trans_le hb_sc_det
        · refine ⟨R, S.card, b_g, by omega, hle, hRa, ha_le, heff_pos, hb_g_li, hb_g_v, ?_⟩
          have hmin : effCapG_14 R S.card = m_g := by
            simp [effCapG_14, hopt, Nat.min_eq_right (Nat.le_of_not_ge hcmp)]
          rw [hmin, ← gramMat_eq_mul_transpose (fun k s => (b_g k s : ℝ))]
          exact hb_g_det
    · right
      let b_tr : Fin 9 → Fin 14 → ℤ := fun k => h_raw ⟨k.1, by omega⟩
      have hb_liQ : LinearIndependent ℚ (fun k : Fin 9 => vecQ (b_tr k)) :=
        hh_li.comp (fun k : Fin 9 => (⟨k.1, by omega⟩ : Fin R))
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      have hb_liR : LinearIndependent ℝ (fun k : Fin 9 => vecR (b_tr k)) :=
        linearIndependent_real_of_rat hb_liQ
      have hb_v : ∀ k : Fin 9, ∑ s : Fin 14, b_tr k s * (v s : ℤ) = 0 :=
        fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).2
      have hdet_tr : (gramMat (fun k : Fin 9 => vecR (b_tr k))).det ≤ ((10604499373 : ℕ) : ℝ) := by
        have hhad := gramMat_det_le_prod_normSq (fun k : Fin 9 => vecR (b_tr k))
        have hterm : ∀ k : Fin 9, normSq (vecR (b_tr k)) ≤ (13 : ℝ) := fun k => by
          have hkO := Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)
          have htern := (mem_ternaryRels.mp hkO.1).1
          have hns_eq : normSq (vecR (b_tr k)) = (l1Weight (b_tr k) : ℝ) := by
            unfold normSq l1Weight vecR
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rcases htern s with hs | hs | hs <;> simp [b_tr, hs]
          rw [hns_eq]
          have hle_n : l1Weight (b_tr k) ≤ 14 := by
            unfold l1Weight
            calc ∑ s : Fin 14, (b_tr k s).natAbs
                ≤ ∑ _s : Fin 14, 1 := Finset.sum_le_sum fun s _ => by
                    rcases htern s with hs | hs | hs <;> simp [b_tr, hs]
              _ = 14 := by simp
          have hodd : l1Weight (b_tr k) % 2 = 1 := Nat.odd_iff.mp hkO.2
          exact_mod_cast (by omega : l1Weight (b_tr k) ≤ 13)
        have hprod : ∏ k : Fin 9, normSq (vecR (b_tr k)) ≤ ((10604499373 : ℕ) : ℝ) := by
          calc ∏ k : Fin 9, normSq (vecR (b_tr k))
              ≤ ∏ _k : Fin 9, (13 : ℝ) :=
                prod_le_prod_nonneg Finset.univ (fun k _ => normSq_nonneg _) (fun k _ => hterm k)
            _ = ((10604499373 : ℕ) : ℝ) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
        exact hhad.trans hprod
      refine ⟨b_tr, hb_liR, hb_v, ?_⟩
      rw [← gramMat_eq_mul_transpose (fun k s => (b_tr k s : ℝ))]
      exact hdet_tr


private theorem effCapG_14_zero_3 : ∀ a, 4 ≤ a → a ≤ 14 → effCapG_14 3 a = 0 := by
  decide +kernel
private theorem effCapG_14_rowCap_4 : ∀ a, 5 ≤ a → a ≤ 14 → effCapG_14 4 a ≤ 585 := by
  decide +kernel
private theorem effCapG_14_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 14 → effCapG_14 5 a ≤ 7605 := by
  decide +kernel
private theorem effCapG_14_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 14 → effCapG_14 6 a ≤ 98865 := by
  decide +kernel
private theorem effCapG_14_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 14 → effCapG_14 7 a ≤ 1285245 := by
  decide +kernel
private theorem effCapG_14_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 14 → effCapG_14 8 a ≤ 33046166 := by
  decide +kernel
private theorem effCapG_14_rowCap_9 : ∀ a, 10 ≤ a → a ≤ 14 → effCapG_14 9 a ≤ 10604499373 := by
  decide +kernel

def B_tgt_fourteen_W_G : ℚ := 1666 / 5
def primes_fourteen_W_G : List ℕ := [
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 251, 257, 263, 269, 271, 277,
  281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
  383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
  479, 487, 491, 509, 521, 523, 541
]
def NQ_fourteen_W_G : ℕ := 14432216901246084494631676686718587419725249588068503034828052817259007662314498418145821056188048687929052474304799414515574513931941498173
def modulus_fourteen_W_G : ℕ := 5200793682533039008485471010825910162572190941556365753630637113227456001191652649963028075807925225182113349640477517014832431840514438281622280

theorem primes_fourteen_W_G_primeCert_ok :
    StagedCells.checkPrimeCert 360360 B_tgt_fourteen_W_G primes_fourteen_W_G
      334 16 5 100 modulus_fourteen_W_G = true := by
  decide +kernel

private theorem mod_fourteen_W_G_eq : 360360 * NQ_fourteen_W_G = modulus_fourteen_W_G := by
  decide +kernel

def B_mid0_fourteen_W_G : ℚ := 367

def chain_14_G_m0_r0 : WIntervalChainRat := {
  r := 0,
  X := 784 / 961,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
    B' := 20669 / 50,
    cert := { m := 826, r := 19 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 42583000000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 17 / 1000, 59 / 2000, 41 / 1000, 107 / 2000, 3 / 50, 8 / 105, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 2191 / 5000000, 6269 / 10000000, 2043 / 1000000, 27241 / 10000000, 18161 / 5000000, 4843 / 1000000, 8819 / 1000000, 167783 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 40813 / 100,
        cert := { m := 816, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((4, 9), .pdd (31100) { m := 826, r := 7 / 10, t := 2 } 414 2 3 10),
        ((4, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((5, 8), .pdd (163000) { m := 826, r := 0, t := 1 } 414 0 0 1),
        ((5, 9), .dmax { m := 734, r := 0, t := 1 }),
        ((6, 7), .pdd (1100000) { m := 826, r := 0, t := 1 } 414 0 0 1),
        ((6, 8), .pdd (318000) { m := 826, r := 0, t := 1 } 414 0 0 1),
        ((7, 6), .pdd (15200000) { m := 826, r := 7 / 10, t := 2 } 414 8 77 1000),
        ((7, 7), .pdd (2660000) { m := 826, r := 0, t := 1 } 414 0 0 1)
      ]
    },
    {
      lamPrev := 20119000000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 1 / 50, 31 / 1000, 41 / 1000, 107 / 2000, 139 / 2000, 8 / 105, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 2191 / 5000000, 2677 / 2500000, 21957 / 10000000, 29277 / 10000000, 1003 / 250000, 26747 / 5000000, 35663 / 5000000, 167783 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 40347 / 100,
        cert := { m := 806, r := 47 / 50, t := 4 }
      },
      closures := [
        ((3, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((4, 9), .pdd (18900) { m := 816, r := 0, t := 1 } 409 0 0 1),
        ((4, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((7, 6), .pdd (5370000) { m := 816, r := 0, t := 1 } 409 4 217 1000),
        ((7, 7), .pdd (1050000) { m := 816, r := 0, t := 1 } 409 0 0 1)
      ]
    },
    {
      lamPrev := 10334000000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 13 / 1000, 47 / 2000, 31 / 1000, 21 / 500, 107 / 2000, 141 / 2000, 8 / 105, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 1463 / 2500000, 543 / 400000, 18101 / 10000000, 2989 / 1000000, 19927 / 5000000, 53139 / 10000000, 70853 / 10000000, 167783 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 40113 / 100,
        cert := { m := 802, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((5, 7), .pdd (185000) { m := 806, r := 9 / 10, t := 4 } 404 4 132 1000),
        ((5, 8), .pdd (62400) { m := 806, r := 0, t := 1 } 404 0 0 1),
        ((5, 9), .dmax { m := 734, r := 0, t := 1 }),
        ((7, 6), .pdd (2830000) { m := 806, r := 0, t := 1 } 404 0 0 1),
        ((7, 7), .pdd (613000) { m := 806, r := 0, t := 1 } 404 0 0 1)
      ]
    },
    {
      lamPrev := 7398400000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 29 / 2000, 47 / 2000, 31 / 1000, 91 / 2000, 107 / 2000, 141 / 2000, 31 / 400, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 3751 / 5000000, 3217 / 2500000, 8579 / 5000000, 7783 / 2500000, 4151 / 1000000, 55347 / 10000000, 73797 / 10000000, 79867 / 5000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 19967 / 50,
        cert := { m := 798, r := 17 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 734, r := 0, t := 1 }),
        ((5, 7), .pdd (125000) { m := 802, r := 13 / 50, t := 2 } 402 32 27 1000),
        ((5, 8), .pdd (43600) { m := 802, r := 0, t := 1 } 402 0 0 1),
        ((5, 9), .dmax { m := 734, r := 0, t := 1 }),
        ((8, 5), .pdd (44400000) { m := 802, r := 1 / 5, t := 2 } 402 16 54 1000),
        ((8, 6), .pdd (4770000) { m := 802, r := 0, t := 1 } 402 0 0 1)
      ]
    },
    {
      lamPrev := 5732700000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 31 / 2000, 47 / 2000, 33 / 1000, 6 / 125, 7 / 125, 141 / 2000, 41 / 500, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 4351 / 5000000, 6239 / 5000000, 21467 / 10000000, 34771 / 10000000, 23181 / 5000000, 61817 / 10000000, 82423 / 10000000, 65513 / 5000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 9881 / 25,
        cert := { m := 790, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 734, r := 0, t := 1 }),
        ((4, 8), .pdd (18200) { m := 798, r := 3 / 5, t := 2 } 400 4 165 1000),
        ((4, 9), .dmax { m := 734, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((5, 7), .pdd (93700) { m := 798, r := 3 / 5, t := 2 } 400 4 16 100),
        ((5, 8), .pdd (33600) { m := 798, r := 0, t := 1 } 400 0 0 1),
        ((5, 9), .dmax { m := 734, r := 0, t := 1 }),
        ((6, 6), .pdd (923000) { m := 798, r := 3 / 5, t := 2 } 400 4 16 100),
        ((6, 7), .pdd (219000) { m := 798, r := 0, t := 1 } 400 0 0 1),
        ((6, 8), .pdd (78600) { m := 798, r := 0, t := 1 } 400 0 0 1),
        ((8, 5), .pdd (28300000) { m := 798, r := 3 / 5, t := 4 } 400 8 82 1000),
        ((8, 6), .pdd (3230000) { m := 798, r := 0, t := 1 } 400 0 0 1)
      ]
    },
    {
      lamPrev := 3191400000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 17 / 1000, 47 / 2000, 19 / 500, 107 / 2000, 129 / 2000, 141 / 2000, 93 / 1000, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [999 / 10000000, 9037 / 10000000, 241 / 200000, 27261 / 10000000, 36349 / 10000000, 24233 / 5000000, 32311 / 5000000, 17243 / 2000000, 57477 / 5000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 39253 / 100,
        cert := { m := 785, r := 3 / 50, t := 2 }
      },
      closures := [
        ((1, 13), .dmax { m := 734, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 734, r := 0, t := 1 }),
        ((4, 8), .pdd (10200) { m := 790, r := 0, t := 1 } 396 4 19 100),
        ((4, 9), .dmax { m := 734, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((5, 7), .pdd (49700) { m := 790, r := 0, t := 1 } 396 1 7 10),
        ((5, 8), .pdd (19000) { m := 790, r := 0, t := 1 } 396 0 0 1),
        ((5, 9), .dmax { m := 734, r := 0, t := 1 }),
        ((6, 6), .pdd (403000) { m := 790, r := 12 / 25, t := 2 } 396 16 47 1000),
        ((6, 7), .pdd (104000) { m := 790, r := 0, t := 1 } 396 0 0 1),
        ((6, 8), .pdd (39900) { m := 790, r := 0, t := 1 } 396 0 0 1),
        ((8, 5), .pdd (10200000) { m := 790, r := 2 / 5, t := 2 } 396 8 95 1000),
        ((8, 6), .pdd (1330000) { m := 790, r := 0, t := 1 } 396 0 0 1)
      ]
    },
    {
      lamPrev := 2167700000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 17 / 1000, 47 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 141 / 2000, 47 / 500, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1439 / 10000000, 553 / 625000, 5899 / 5000000, 27261 / 10000000, 36349 / 10000000, 24233 / 5000000, 32311 / 5000000, 17243 / 2000000, 57477 / 5000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 39027 / 100,
        cert := { m := 780, r := 27 / 50, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 734, r := 0, t := 1 }),
        ((4, 8), .pdd (7150) { m := 785, r := 0, t := 1 } 393 1 4 10),
        ((4, 9), .dmax { m := 734, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((6, 6), .pdd (235000) { m := 785, r := 0, t := 1 } 393 4 117 1000),
        ((6, 7), .pdd (64500) { m := 785, r := 0, t := 1 } 393 0 0 1),
        ((6, 8), .pdd (25700) { m := 785, r := 0, t := 1 } 393 0 0 1),
        ((8, 5), .pdd (6380000) { m := 785, r := 0, t := 1 } 393 0 0 1),
        ((8, 6), .pdd (909000) { m := 785, r := 0, t := 1 } 393 0 0 1)
      ]
    },
    {
      lamPrev := 1569900000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 17 / 1000, 47 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 37 / 500, 47 / 500, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1959 / 10000000, 69 / 80000, 11501 / 10000000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 38847 / 100,
        cert := { m := 776, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 734, r := 0, t := 1 }),
        ((7, 5), .pdd (2950000) { m := 780, r := 1 / 2, t := 2 } 391 8 9 100),
        ((7, 6), .pdd (452000) { m := 780, r := 0, t := 1 } 391 0 0 1),
        ((7, 7), .pdd (130000) { m := 780, r := 0, t := 1 } 391 0 0 1)
      ]
    },
    {
      lamPrev := 1212700000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 17 / 1000, 1 / 40, 41 / 1000, 107 / 2000, 141 / 2000, 79 / 1000, 47 / 500, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1959 / 10000000, 9599 / 10000000, 6719 / 5000000, 1353 / 500000, 36081 / 10000000, 12027 / 2500000, 12829 / 2000000, 85527 / 10000000, 28509 / 2500000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 7739 / 20,
        cert := { m := 773, r := 9 / 10, t := 6 }
      },
      closures := [
        ((3, 9), .pdd (1380) { m := 776, r := 9 / 10, t := 2 } 389 1 53 100),
        ((3, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((7, 5), .pdd (1880000) { m := 776, r := 9 / 10, t := 4 } 389 4 13 100),
        ((7, 6), .pdd (305000) { m := 776, r := 0, t := 1 } 389 0 0 1),
        ((7, 7), .pdd (91400) { m := 776, r := 0, t := 1 } 389 0 0 1)
      ]
    },
    {
      lamPrev := 976790000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 17 / 1000, 27 / 1000, 41 / 1000, 107 / 2000, 141 / 2000, 167 / 2000, 47 / 500, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1959 / 10000000, 9599 / 10000000, 8799 / 5000000, 669 / 250000, 223 / 62500, 23787 / 5000000, 63433 / 10000000, 42289 / 5000000, 112771 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 38553 / 100,
        cert := { m := 771, r := 3 / 50, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (5632 / 5) { m := 773, r := 9 / 10, t := 6 } 387 4 125 10000),
        ((3, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((7, 5), .pdd (1280000) { m := 773, r := 9 / 10, t := 4 } 387 1 5 100),
        ((7, 6), .pdd (218000) { m := 773, r := 0, t := 1 } 387 0 0 1),
        ((7, 7), .pdd (67600) { m := 773, r := 0, t := 1 } 387 0 0 1)
      ]
    },
    {
      lamPrev := 797550000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 17 / 1000, 57 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 11 / 125, 47 / 500, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1959 / 10000000, 9599 / 10000000, 19943 / 10000000, 26591 / 10000000, 7091 / 2000000, 23637 / 5000000, 7879 / 1250000, 84043 / 10000000, 56029 / 5000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 9623 / 25,
        cert := { m := 769, r := 21 / 25, t := 6 }
      },
      closures := [
        ((3, 9), .pdd (948) { m := 771, r := 0, t := 1 } 386 4 117 1000),
        ((3, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((7, 5), .pdd (893000) { m := 771, r := 0, t := 1 } 386 8 587 10000),
        ((7, 6), .pdd (160000) { m := 771, r := 0, t := 1 } 386 0 0 1),
        ((7, 7), .pdd (51000) { m := 771, r := 0, t := 1 } 386 0 0 1)
      ]
    },
    {
      lamPrev := 731040000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 17 / 1000, 29 / 1000, 41 / 1000, 107 / 2000, 141 / 2000, 9 / 100, 47 / 500, 101 / 1000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1959 / 10000000, 9599 / 10000000, 4071 / 2000000, 27141 / 10000000, 36189 / 10000000, 12063 / 2500000, 4021 / 625000, 42891 / 5000000, 114377 / 10000000, 947 / 31250, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 3841 / 10,
        cert := { m := 768, r := 1 / 5, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (886) { m := 769, r := 4 / 5, t := 2 } 385 0 0 1),
        ((3, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((7, 5), .pdd (765000) { m := 769, r := 21 / 25, t := 4 } 385 1 8 100),
        ((7, 6), .pdd (140000) { m := 769, r := 0, t := 1 } 385 0 0 1),
        ((7, 7), .pdd (45200) { m := 769, r := 0, t := 1 } 385 0 0 1),
        ((9, 4), .pdd (70700000) { m := 769, r := 4 / 5, t := 4 } 385 1 8 100),
        ((9, 5), .pdd (4070000) { m := 769, r := 0, t := 1 } 385 0 0 1)
      ]
    },
    {
      lamPrev := 650230000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 17 / 1000, 3 / 100, 41 / 1000, 109 / 2000, 141 / 2000, 37 / 400, 47 / 500, 209 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1959 / 10000000, 9599 / 10000000, 2729 / 1250000, 2911 / 1000000, 19407 / 5000000, 51753 / 10000000, 13801 / 2000000, 92007 / 10000000, 122677 / 10000000, 274273 / 10000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 38137 / 100,
        cert := { m := 762, r := 37 / 50, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (800) { m := 768, r := 0, t := 1 } 385 4 22 100),
        ((3, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((5, 6), .pdd (43600) { m := 768, r := 0, t := 1 } 385 8 1125 10000),
        ((5, 7), .pdd (14400) { m := 768, r := 0, t := 1 } 385 0 0 1),
        ((5, 8), .pdd (6540) { m := 768, r := 0, t := 1 } 385 0 0 1),
        ((5, 9), .dmax { m := 734, r := 0, t := 1 }),
        ((7, 5), .pdd (626000) { m := 768, r := 1 / 5, t := 2 } 385 32 28 1000),
        ((7, 6), .pdd (117000) { m := 768, r := 0, t := 1 } 385 0 0 1),
        ((7, 7), .pdd (38600) { m := 768, r := 0, t := 1 } 385 0 0 1),
        ((9, 4), .pdd (53300000) { m := 768, r := 1 / 5, t := 4 } 385 64 14 1000),
        ((9, 5), .pdd (3200000) { m := 768, r := 0, t := 1 } 385 0 0 1)
      ]
    },
    {
      lamPrev := 439980000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 17 / 1000, 31 / 1000, 9 / 200, 61 / 1000, 141 / 2000, 377 / 4000, 47 / 500, 231 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1959 / 10000000, 9599 / 10000000, 2467 / 1000000, 16447 / 5000000, 43859 / 10000000, 58479 / 10000000, 77973 / 10000000, 25991 / 2500000, 19159 / 1250000, 204363 / 10000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 18837 / 50,
        cert := { m := 753, r := 12 / 25, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (619) { m := 762, r := 0, t := 1 } 382 0 0 1),
        ((3, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((4, 7), .pdd (4690) { m := 762, r := 7 / 10, t := 2 } 382 2 315 1000),
        ((4, 8), .pdd (2230) { m := 762, r := 0, t := 1 } 382 0 0 1),
        ((4, 9), .dmax { m := 734, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((5, 6), .pdd (25100) { m := 762, r := 7 / 10, t := 4 } 382 16 39 1000),
        ((5, 7), .pdd (8790) { m := 762, r := 0, t := 1 } 382 0 0 1),
        ((5, 8), .pdd (4170) { m := 762, r := 0, t := 1 } 382 0 0 1),
        ((5, 9), .dmax { m := 734, r := 0, t := 1 }),
        ((7, 5), .pdd (384000) { m := 762, r := 0, t := 1 } 382 0 0 1),
        ((7, 6), .pdd (78600) { m := 762, r := 0, t := 1 } 382 0 0 1),
        ((7, 7), .pdd (27500) { m := 762, r := 0, t := 1 } 382 0 0 1),
        ((9, 4), .pdd (21500000) { m := 762, r := 7 / 10, t := 4 } 382 16 393 10000),
        ((9, 5), .pdd (1500000) { m := 762, r := 0, t := 1 } 382 0 0 1)
      ]
    },
    {
      lamPrev := 227050000000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 17 / 1000, 31 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 1 / 10, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [3239 / 10000000, 8319 / 10000000, 12969 / 5000000, 4323 / 1250000, 46113 / 10000000, 12297 / 2000000, 4099 / 500000, 109307 / 10000000, 145743 / 10000000, 48581 / 2500000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 18641 / 50,
        cert := { m := 745, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 734, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 734, r := 0, t := 1 }),
        ((4, 7), .pdd (2490) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((4, 8), .pdd (1270) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((4, 9), .dmax { m := 734, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((5, 6), .pdd (13000) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((5, 7), .pdd (5030) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((5, 8), .pdd (2560) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((5, 9), .dmax { m := 734, r := 0, t := 1 }),
        ((6, 5), .pdd (103000) { m := 753, r := 0, t := 1 } 377 1 2 10),
        ((6, 6), .pdd (24600) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((6, 7), .pdd (9490) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((6, 8), .pdd (4840) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((8, 4), .pdd (4600000) { m := 753, r := 12 / 25, t := 2 } 377 2 13 100),
        ((8, 5), .pdd (413000) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((8, 6), .pdd (98100) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((9, 4), .pdd (5500000) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((9, 5), .pdd (493000) { m := 753, r := 0, t := 1 } 377 0 0 1)
      ]
    },
    {
      lamPrev := 129740000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 17 / 1000, 73 / 2000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [4953 / 10000000, 1321 / 2000000, 12969 / 5000000, 4323 / 1250000, 46113 / 10000000, 12297 / 2000000, 4099 / 500000, 109307 / 10000000, 145743 / 10000000, 48581 / 2500000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 18573 / 50,
        cert := { m := 742, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 734, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 8), .pdd (411) { m := 745, r := 3 / 5, t := 2 } 373 1 18 100),
        ((3, 9), .pdd (260) { m := 745, r := 0, t := 1 } 373 0 0 1),
        ((3, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((8, 4), .pdd (1400000) { m := 745, r := 0, t := 1 } 373 0 0 1),
        ((8, 5), .pdd (155000) { m := 745, r := 0, t := 1 } 373 0 0 1),
        ((8, 6), .pdd (41900) { m := 745, r := 0, t := 1 } 373 0 0 1)
      ]
    },
    {
      lamPrev := 106860000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 37 / 2000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [33 / 62500, 839 / 1000000, 517 / 200000, 3447 / 1000000, 1149 / 250000, 6129 / 1000000, 2043 / 250000, 681 / 62500, 14529 / 1000000, 19373 / 1000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 9238 / 25,
        cert := { m := 739, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 8), .pdd (357) { m := 742, r := 0, t := 1 } 372 1 5 10),
        ((3, 9), .pdd (230) { m := 742, r := 0, t := 1 } 372 0 0 1),
        ((3, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 734, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 80967000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 41 / 2000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [33 / 62500, 1151 / 1000000, 1287 / 500000, 429 / 125000, 143 / 31250, 3051 / 500000, 1017 / 125000, 339 / 31250, 226 / 15625, 9643 / 500000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 7351 / 20,
        cert := { m := 735, r := 1 / 10, t := 4 }
      },
      closures := [
        ((2, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 734, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 61135000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 9 / 400, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [33 / 62500, 299 / 200000, 8 / 3125, 1707 / 500000, 4553 / 1000000, 6071 / 1000000, 1619 / 200000, 5397 / 500000, 14393 / 1000000, 19191 / 1000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 36601 / 100,
        cert := { m := 732, r := 1 / 50, t := 2 }
      },
      closures := [
        ((2, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 734, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_m0_r0_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_mid0_fourteen_W_G none caps_14_w7_1 chain_14_G_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_fourteen_W_G_m0
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (_hgenum : GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14)
    (hprime_divs : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fourteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 14 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_fourteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_fourteen_W_G primes_fourteen_W_G
    334 16 5 100 modulus_fourteen_W_G primes_fourteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_G.toFinset, q) = NQ_fourteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_G_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 14) (M := 128)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_fourteen_W_G) (Q := primes_fourteen_W_G.toFinset) (facs := facsBase14)
    (tab := GcdShiftGen.dmaxTable 14) (Mn := StagedCellsLow.sharpM_14)
    (B_mid := B_mid0_fourteen_W_G) (H0 := 961) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_14_ok hdvd GcdShiftGen.checkDmaxTable_14_ok sharpM_14_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_14_w7_1 chain_14_G_m0_r0
    rfl (by norm_num [chain_14_G_m0_r0]) rfl (by norm_num [chain_14_G_m0_r0])
    (fun k₀ hmax => h0_shape_fourteen_961 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_14_G_m0_r0, caps_14_w7_1] using rppAllOKWRat_of_checkRatCapsNat caps_14_w7_1_ok j hj1 hjle R hR0
        (by simpa [caps_14_w7_1] using hRle) (by simpa [caps_14_w7_1] using hcap_ne) s hs)
    chain_14_G_m0_r0_ok

def B_mid1_fourteen_W_G : ℚ := 366

def chain_14_G_m1_r0 : WIntervalChainRat := {
  r := 0,
  X := 784 / 961,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
    B' := 20669 / 50,
    cert := { m := 826, r := 19 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 42583000000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 17 / 1000, 31 / 1000, 41 / 1000, 107 / 2000, 141 / 2000, 8 / 105, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 2191 / 5000000, 6269 / 10000000, 143 / 62500, 30507 / 10000000, 40677 / 10000000, 13559 / 2500000, 14463 / 2000000, 167783 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 8127 / 20,
        cert := { m := 812, r := 7 / 10, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 732, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((4, 9), .pdd (110) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((4, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((5, 8), .pdd (290) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((5, 9), .dmax { m := 732, r := 0, t := 1 }),
        ((6, 7), .pdd (714) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((6, 8), .pdd (565) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((7, 6), .pdd (1650) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((7, 7), .pdd (1160) { m := 734, r := 0, t := 1 } 367 0 0 1)
      ]
    },
    {
      lamPrev := 15598000000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 41 / 2000, 31 / 1000, 23 / 500, 111 / 2000, 141 / 2000, 21 / 250, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 2191 / 5000000, 5759 / 5000000, 21627 / 10000000, 18163 / 5000000, 9687 / 2000000, 1683 / 250000, 561 / 62500, 119681 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 19969 / 50,
        cert := { m := 798, r := 19 / 25, t := 4 }
      },
      closures := [
        ((3, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((5, 7), .pdd (425) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((5, 8), .pdd (322) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((5, 9), .dmax { m := 732, r := 0, t := 1 }),
        ((6, 6), .pdd (1420) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((6, 7), .pdd (939) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((6, 8), .pdd (712) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((8, 5), .pdd (8800) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((8, 6), .pdd (4540) { m := 734, r := 0, t := 1 } 367 0 0 1)
      ]
    },
    {
      lamPrev := 5764100000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 3 / 200, 47 / 2000, 19 / 500, 107 / 2000, 67 / 1000, 141 / 2000, 47 / 500, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 2023 / 2500000, 409 / 312500, 27261 / 10000000, 36349 / 10000000, 24233 / 5000000, 32311 / 5000000, 17243 / 2000000, 57477 / 5000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 39341 / 100,
        cert := { m := 786, r := 41 / 50, t := 6 }
      },
      closures := [
        ((2, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 732, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((4, 8), .pdd (180) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((4, 9), .pdd (143) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((4, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((5, 7), .pdd (462) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((5, 8), .pdd (335) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((5, 9), .dmax { m := 732, r := 0, t := 1 }),
        ((6, 6), .pdd (1430) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((6, 7), .pdd (896) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((6, 8), .pdd (650) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((8, 5), .pdd (10500) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((8, 6), .pdd (4980) { m := 734, r := 0, t := 1 } 367 0 0 1)
      ]
    },
    {
      lamPrev := 2457700000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 17 / 1000, 47 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 2 / 25, 47 / 500, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [999 / 10000000, 9037 / 10000000, 241 / 200000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 39253 / 100,
        cert := { m := 785, r := 3 / 50, t := 2 }
      },
      closures := [
        ((1, 13), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 732, r := 0, t := 1 }),
        ((4, 8), .pdd (211) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((4, 9), .pdd (162) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((4, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((6, 6), .pdd (1820) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((6, 7), .pdd (1080) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((6, 8), .pdd (758) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((7, 5), .pdd (8750) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((7, 6), .pdd (3890) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((7, 7), .pdd (2310) { m := 734, r := 0, t := 1 } 367 0 0 1)
      ]
    },
    {
      lamPrev := 2166300000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 17 / 1000, 3 / 125, 41 / 1000, 107 / 2000, 141 / 2000, 41 / 500, 47 / 500, 1 / 10, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1209 / 10000000, 4677 / 5000000, 12473 / 10000000, 13601 / 5000000, 3627 / 1000000, 1209 / 250000, 403 / 62500, 42987 / 5000000, 14329 / 1250000, 7777 / 250000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 19541 / 50,
        cert := { m := 781, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 732, r := 0, t := 1 }),
        ((3, 9), .pdd (468 / 5) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((3, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((7, 5), .pdd (8760) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((7, 6), .pdd (3850) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((7, 7), .pdd (2280) { m := 734, r := 0, t := 1 } 367 0 0 1)
      ]
    },
    {
      lamPrev := 1696000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 17 / 1000, 51 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 173 / 2000, 47 / 500, 203 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1689 / 10000000, 9869 / 10000000, 903 / 625000, 1393 / 500000, 37147 / 10000000, 4953 / 1000000, 1651 / 250000, 44027 / 5000000, 58703 / 5000000, 298991 / 10000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 19317 / 50,
        cert := { m := 772, r := 17 / 25, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 732, r := 0, t := 1 }),
        ((3, 9), .pdd (469 / 5) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((3, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((7, 5), .pdd (8660) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((7, 6), .pdd (3730) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((7, 7), .pdd (2170) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((9, 4), .pdd (179000) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((9, 5), .pdd (41200) { m := 734, r := 0, t := 1 } 367 0 0 1)
      ]
    },
    {
      lamPrev := 895390000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 17 / 1000, 3 / 100, 83 / 2000, 57 / 1000, 141 / 2000, 377 / 4000, 47 / 500, 23 / 200, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1959 / 10000000, 9599 / 10000000, 24437 / 10000000, 16443 / 5000000, 5487 / 1250000, 58529 / 10000000, 78039 / 10000000, 104053 / 10000000, 19159 / 1250000, 204363 / 10000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 18839 / 50,
        cert := { m := 753, r := 14 / 25, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 732, r := 0, t := 1 }),
        ((3, 9), .pdd (941 / 10) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((3, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((4, 7), .pdd (422) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((4, 8), .pdd (282) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((4, 9), .dmax { m := 732, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((5, 6), .pdd (1420) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((5, 7), .pdd (794) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((5, 8), .pdd (531) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((5, 9), .dmax { m := 732, r := 0, t := 1 }),
        ((7, 5), .pdd (9600) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((7, 6), .pdd (3930) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((7, 7), .pdd (2200) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((9, 4), .pdd (178000) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((9, 5), .pdd (38000) { m := 734, r := 0, t := 1 } 367 0 0 1)
      ]
    },
    {
      lamPrev := 228490000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 17 / 1000, 4 / 125, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 221 / 2000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [2889 / 10000000, 8669 / 10000000, 12969 / 5000000, 4323 / 1250000, 46113 / 10000000, 12297 / 2000000, 4099 / 500000, 109307 / 10000000, 145743 / 10000000, 48581 / 2500000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 37333 / 100,
        cert := { m := 746, r := 33 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 732, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 732, r := 0, t := 1 }),
        ((3, 8), .pdd (179) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((3, 9), .pdd (128) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((3, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((4, 7), .pdd (532) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((4, 8), .pdd (335) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((4, 9), .dmax { m := 732, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((5, 6), .pdd (2070) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((5, 7), .pdd (1070) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((5, 8), .pdd (677) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((5, 9), .dmax { m := 732, r := 0, t := 1 }),
        ((6, 5), .pdd (10700) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((6, 6), .pdd (3920) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((6, 7), .pdd (2030) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((6, 8), .pdd (1280) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((8, 4), .pdd (179000) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((8, 5), .pdd (32300) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((8, 6), .pdd (11800) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((9, 4), .pdd (283000) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((9, 5), .pdd (51000) { m := 734, r := 0, t := 1 } 367 0 0 1)
      ]
    },
    {
      lamPrev := 139580000000000000000000000,
      nextRow := {
        Rs := [11 / 1000, 17 / 1000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [4839 / 10000000, 6719 / 10000000, 12969 / 5000000, 4323 / 1250000, 46113 / 10000000, 12297 / 2000000, 4099 / 500000, 109307 / 10000000, 145743 / 10000000, 48581 / 2500000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 37151 / 100,
        cert := { m := 743, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 12), .dmax { m := 732, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 732, r := 0, t := 1 }),
        ((3, 8), .pdd (179) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((3, 9), .pdd (125) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((3, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((8, 4), .pdd (228000) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((8, 5), .pdd (38700) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((8, 6), .pdd (13600) { m := 734, r := 0, t := 1 } 367 0 0 1)
      ]
    },
    {
      lamPrev := 107520000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 7 / 400, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [131 / 250000, 699 / 1000000, 2589 / 1000000, 3453 / 1000000, 921 / 200000, 6141 / 1000000, 8189 / 1000000, 10919 / 1000000, 14559 / 1000000, 19413 / 1000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 18537 / 50,
        cert := { m := 741, r := 12 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 732, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 732, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 96418000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 9 / 500, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [33 / 62500, 383 / 500000, 2587 / 1000000, 69 / 20000, 4601 / 1000000, 1227 / 200000, 8181 / 1000000, 2727 / 250000, 909 / 62500, 19393 / 1000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 3701 / 10,
        cert := { m := 740, r := 1 / 5, t := 4 }
      },
      closures := [
        ((2, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 732, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 87979000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 19 / 1000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [33 / 62500, 457 / 500000, 1291 / 500000, 3443 / 1000000, 4591 / 1000000, 3061 / 500000, 8163 / 1000000, 2177 / 200000, 7257 / 500000, 2419 / 125000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 18449 / 50,
        cert := { m := 737, r := 24 / 25, t := 6 }
      },
      closures := [
        ((2, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 732, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 74979000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 1 / 50, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [33 / 62500, 107 / 100000, 161 / 62500, 687 / 200000, 4581 / 1000000, 1527 / 250000, 1629 / 200000, 543 / 50000, 14481 / 1000000, 19309 / 1000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 36801 / 100,
        cert := { m := 736, r := 1 / 50, t := 2 }
      },
      closures := [
        ((2, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 732, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 65219000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 21 / 1000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [33 / 62500, 617 / 500000, 257 / 100000, 3427 / 1000000, 457 / 100000, 3047 / 500000, 4063 / 500000, 2167 / 200000, 14447 / 1000000, 19263 / 1000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 18357 / 50,
        cert := { m := 734, r := 7 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 732, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 57621000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 11 / 500, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [33 / 62500, 703 / 500000, 641 / 250000, 3419 / 1000000, 4559 / 1000000, 6079 / 1000000, 4053 / 500000, 1351 / 125000, 14411 / 1000000, 3843 / 200000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 9159 / 25,
        cert := { m := 732, r := 18 / 25, t := 6 }
      },
      closures := [
        ((2, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 732, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 51568000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 9 / 400, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000, 267 / 2000, 11 / 60, 4 / 15, 13 / 30],
        ds := [33 / 62500, 299 / 200000, 2567 / 1000000, 3423 / 1000000, 913 / 200000, 6087 / 1000000, 2029 / 250000, 5411 / 500000, 1443 / 100000, 481 / 25000, 63149 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 9147 / 25,
        cert := { m := 731, r := 19 / 25, t := 6 }
      },
      closures := [
        ((2, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 732, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 732, r := 0, t := 1 }),
        ((10, 3), .pdd (55100000) { m := 732, r := 7 / 10, t := 4 } 367 8 8 100),
        ((10, 4), .pdd (1310000) { m := 732, r := 0, t := 1 } 367 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_m1_r0_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_mid1_fourteen_W_G (some B_mid0_fourteen_W_G) caps_14_w7_1 chain_14_G_m1_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_fourteen_W_G_m1
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14)
    (hprime_divs : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fourteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 14 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_fourteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_fourteen_W_G primes_fourteen_W_G
    334 16 5 100 modulus_fourteen_W_G primes_fourteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_G.toFinset, q) = NQ_fourteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_G_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 14) (M := 128)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_fourteen_W_G) (Q := primes_fourteen_W_G.toFinset) (facs := facsBase14)
    (tab := GcdShiftGen.dmaxTable 14) (Mn := StagedCellsLow.sharpM_14)
    (B_mid := B_mid1_fourteen_W_G) (H0 := 961) (B_prior := (some B_mid0_fourteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_14_ok hdvd GcdShiftGen.checkDmaxTable_14_ok sharpM_14_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_fourteen_W_G_m0 hprev hgenum hprime_divs v hv hprim) (by norm_num)
    caps_14_w7_1 chain_14_G_m1_r0
    rfl (by norm_num [chain_14_G_m1_r0]) rfl (by norm_num [chain_14_G_m1_r0])
    (fun k₀ hmax => h0_shape_fourteen_961 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_14_G_m1_r0, caps_14_w7_1] using rppAllOKWRat_of_checkRatCapsNat caps_14_w7_1_ok j hj1 hjle R hR0
        (by simpa [caps_14_w7_1] using hRle) (by simpa [caps_14_w7_1] using hcap_ne) s hs)
    chain_14_G_m1_r0_ok

def B_mid2_fourteen_W_G : ℚ := 351

def chain_14_G_m2_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 4586400 / 2609,
  Dcell := 585,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 10122 / 25,
    cert := { m := 809, r := 19 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 19 / 1000, 31 / 1000, 41 / 1000, 107 / 2000, 141 / 2000, 8 / 105, 1 / 10],
        ds := [453 / 5000000, 2191 / 5000000, 9149 / 10000000, 22581 / 10000000, 30109 / 10000000, 20073 / 5000000, 6691 / 1250000, 71371 / 10000000, 167783 / 10000000],
        B' := 39567 / 100,
        cert := { m := 791, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 10), .pdd (252 / 5) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 9), .pdd (110) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((5, 8), .pdd (278) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 9), .pdd (246) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 7), .pdd (680) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 8), .pdd (543) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 6), .pdd (1560) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 7), .pdd (1110) { m := 732, r := 0, t := 1 } 366 0 0 1)
      ]
    },
    {
      lamPrev := 920560000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 47 / 2000, 71 / 2000, 21 / 400, 63 / 1000, 141 / 2000, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 2191 / 5000000, 8399 / 5000000, 27261 / 10000000, 36349 / 10000000, 24233 / 5000000, 32311 / 5000000, 17243 / 2000000, 57477 / 5000000],
        B' := 19373 / 50,
        cert := { m := 774, r := 23 / 25, t := 6 }
      },
      closures := [
        ((3, 10), .pdd (557 / 10) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 8), .pdd (155) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 9), .pdd (131) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((5, 7), .pdd (359) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 8), .pdd (270) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 9), .pdd (228) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 6), .pdd (1160) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 7), .pdd (765) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 8), .pdd (577) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((8, 5), .pdd (6920) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((8, 6), .pdd (3550) { m := 732, r := 0, t := 1 } 366 0 0 1)
      ]
    },
    {
      lamPrev := 285200000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 3 / 250, 47 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 2 / 25, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 1213 / 2500000, 2041 / 1250000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000],
        B' := 19347 / 50,
        cert := { m := 773, r := 22 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 8), .pdd (181) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 9), .pdd (147) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((5, 7), .pdd (523) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 8), .pdd (374) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 9), .dmax { m := 702, r := 0, t := 1 }),
        ((6, 6), .pdd (1480) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 7), .pdd (911) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 8), .pdd (652) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 5), .pdd (6770) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 6), .pdd (3160) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 7), .pdd (1940) { m := 732, r := 0, t := 1 } 366 0 0 1)
      ]
    },
    {
      lamPrev := 264810000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 1 / 80, 3 / 125, 41 / 1000, 107 / 2000, 141 / 2000, 81 / 1000, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 2671 / 5000000, 4197 / 2500000, 13601 / 5000000, 3627 / 1000000, 1209 / 250000, 403 / 62500, 42987 / 5000000, 14329 / 1250000],
        B' := 19309 / 50,
        cert := { m := 772, r := 9 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 9), .pdd (167 / 2) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 10), .pdd (74) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((7, 5), .pdd (6820) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 6), .pdd (3160) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 7), .pdd (1930) { m := 732, r := 0, t := 1 } 366 0 0 1)
      ]
    },
    {
      lamPrev := 237470000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 1 / 80, 1 / 40, 41 / 1000, 107 / 2000, 141 / 2000, 83 / 1000, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 2671 / 5000000, 4687 / 2500000, 1353 / 500000, 36081 / 10000000, 12027 / 2500000, 12829 / 2000000, 85527 / 10000000, 28509 / 2500000],
        B' := 38563 / 100,
        cert := { m := 771, r := 13 / 50, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (412 / 5) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 10), .pdd (364 / 5) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((7, 5), .pdd (6770) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 6), .pdd (3110) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 7), .pdd (1890) { m := 732, r := 0, t := 1 } 366 0 0 1)
      ]
    },
    {
      lamPrev := 219410000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 13 / 1000, 51 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 21 / 250, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 1463 / 2500000, 1203 / 625000, 6747 / 2500000, 2249 / 625000, 47979 / 10000000, 15993 / 2500000, 5331 / 625000, 113729 / 10000000],
        B' := 9623 / 25,
        cert := { m := 769, r := 21 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 9), .pdd (412 / 5) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 10), .pdd (727 / 10) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((7, 5), .pdd (6840) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 6), .pdd (3120) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 7), .pdd (1890) { m := 732, r := 0, t := 1 } 366 0 0 1)
      ]
    },
    {
      lamPrev := 198260000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 27 / 2000, 13 / 500, 41 / 1000, 107 / 2000, 141 / 2000, 43 / 500, 47 / 500, 203 / 2000],
        ds := [453 / 5000000, 3191 / 5000000, 4937 / 2500000, 13893 / 5000000, 4631 / 1250000, 24699 / 5000000, 8233 / 1250000, 87819 / 10000000, 29273 / 2500000],
        B' := 38291 / 100,
        cert := { m := 765, r := 41 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 9), .pdd (83) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 10), .pdd (73) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((7, 5), .pdd (6780) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 6), .pdd (3070) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 7), .pdd (1850) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((9, 4), .pdd (127500) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((9, 5), .pdd (31800) { m := 732, r := 0, t := 1 } 366 0 0 1)
      ]
    },
    {
      lamPrev := 148760000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 3 / 200, 7 / 250, 41 / 1000, 107 / 2000, 141 / 2000, 91 / 1000, 47 / 500, 107 / 1000],
        ds := [453 / 5000000, 2023 / 2500000, 22357 / 10000000, 481 / 156250, 20523 / 5000000, 54729 / 10000000, 18243 / 2500000, 6081 / 625000, 2027 / 156250],
        B' := 37607 / 100,
        cert := { m := 752, r := 7 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 9), .pdd (831 / 10) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 10), .pdd (362 / 5) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((7, 5), .pdd (6800) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 6), .pdd (3000) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 7), .pdd (1780) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((9, 4), .pdd (129000) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((9, 5), .pdd (31000) { m := 732, r := 0, t := 1 } 366 0 0 1)
      ]
    },
    {
      lamPrev := 56036000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 17 / 1000, 31 / 1000, 6 / 125, 63 / 1000, 9 / 125, 377 / 4000, 47 / 500, 259 / 2000],
        ds := [1959 / 10000000, 9599 / 10000000, 2467 / 1000000, 16447 / 5000000, 43859 / 10000000, 58479 / 10000000, 77973 / 10000000, 25991 / 2500000, 158669 / 5000000],
        B' := 36021 / 100,
        cert := { m := 720, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 9), .pdd (487 / 5) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 10), .pdd (827 / 10) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 7), .pdd (359) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 8), .pdd (239) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 9), .pdd (183) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((5, 6), .pdd (1240) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 7), .pdd (695) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 8), .pdd (463) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 9), .dmax { m := 702, r := 0, t := 1 }),
        ((6, 5), .pdd (6750) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 6), .pdd (2750) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 7), .pdd (1540) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 8), .pdd (1030) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 5), .pdd (10100) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 6), .pdd (4110) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 7), .pdd (2300) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((9, 4), .pdd (128000) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((9, 5), .pdd (27400) { m := 732, r := 0, t := 1 } 366 0 0 1)
      ]
    },
    {
      lamPrev := 5810400000000000000000000,
      nextRow := {
        Rs := [1 / 100, 47 / 2000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000],
        ds := [3999 / 10000000, 2261 / 1250000, 32533 / 10000000, 21689 / 5000000, 297 / 50000, 99 / 12500, 105601 / 10000000, 70401 / 5000000, 23467 / 1250000],
        B' := 34209 / 100,
        cert := { m := 684, r := 9 / 50, t := 2 }
      },
      closures := [
        ((1, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 10), .pdd (287 / 10) { m := 720, r := 0, t := 1 } 361 1 7 10),
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 8), .pdd (478 / 5) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((3, 9), .pdd (747 / 10) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((3, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 7), .pdd (304) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((4, 8), .pdd (208) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((4, 9), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((6, 5), .pdd (4540) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((6, 6), .pdd (1990) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((6, 7), .pdd (1160) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((6, 8), .pdd (793) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((8, 4), .pdd (52600) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((8, 5), .pdd (12900) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((8, 6), .pdd (5640) { m := 720, r := 0, t := 1 } 361 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_m2_i0_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_mid2_fourteen_W_G (some B_mid1_fourteen_W_G) caps_14_w7_1 chain_14_G_m2_i0_r4 = true := by
  decide +kernel

def chain_14_G_m2_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 1973,
  Dcell := 7605,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 19809 / 50,
    cert := { m := 792, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 47 / 2000, 71 / 2000, 1 / 20, 119 / 2000, 141 / 2000, 9 / 100],
        ds := [453 / 5000000, 2191 / 5000000, 8399 / 5000000, 27261 / 10000000, 36349 / 10000000, 24233 / 5000000, 32311 / 5000000, 125177 / 10000000],
        B' := 747 / 2,
        cert := { m := 747, r := 0, t := 1 }
      },
      closures := [
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 10), .pdd (579 / 10) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 8), .pdd (156) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 9), .pdd (136) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((5, 7), .pdd (361) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 8), .pdd (296) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 9), .pdd (259) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 6), .pdd (1160) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 7), .pdd (796) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 8), .pdd (654) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 6), .pdd (2360) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 7), .pdd (1620) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((8, 5), .pdd (6760) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((8, 6), .pdd (3550) { m := 732, r := 0, t := 1 } 366 0 0 1)
      ]
    },
    {
      lamPrev := 29354000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 17 / 1000, 31 / 1000, 99 / 2000, 63 / 1000, 37 / 500, 377 / 4000, 97 / 1000],
        ds := [1959 / 10000000, 9599 / 10000000, 1053 / 400000, 351 / 100000, 117 / 25000, 39 / 6250, 26 / 3125, 55467 / 5000000],
        B' := 8831 / 25,
        cert := { m := 706, r := 12 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 9), .pdd (115) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 7), .pdd (370) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 8), .pdd (264) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 9), .pdd (207) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((5, 6), .pdd (1320) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 7), .pdd (748) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 8), .pdd (533) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 9), .dmax { m := 702, r := 0, t := 1 }),
        ((6, 5), .pdd (6840) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 6), .pdd (2760) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 7), .pdd (1570) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 8), .pdd (1120) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 5), .pdd (10800) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 6), .pdd (4360) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 7), .pdd (2470) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((8, 4), .pdd (128000) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((8, 5), .pdd (26800) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((8, 6), .pdd (10800) { m := 732, r := 0, t := 1 } 366 0 0 1)
      ]
    },
    {
      lamPrev := 1623900000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000],
        ds := [33 / 62500, 1921 / 1000000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8303 / 1000000, 227 / 20000, 7771 / 500000],
        B' := 6613 / 20,
        cert := { m := 661, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 9), .pdd (97 / 5) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((2, 10), .pdd (177 / 10) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 8), .pdd (103 / 2) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((3, 9), .pdd (451 / 10) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((3, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((6, 5), .pdd (1310) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((6, 6), .pdd (733) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((6, 7), .pdd (515) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((6, 8), .pdd (427) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((8, 4), .pdd (10100) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((8, 5), .pdd (3720) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((8, 6), .pdd (2080) { m := 706, r := 0, t := 1 } 354 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_m2_i0_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_mid2_fourteen_W_G (some B_mid1_fourteen_W_G) caps_14_w7_1 chain_14_G_m2_i0_r5 = true := by
  decide +kernel

def chain_14_G_m2_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000],
    B' := 19181 / 50,
    cert := { m := 767, r := 6 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 93567000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 33 / 2000, 31 / 1000, 41 / 1000, 107 / 2000, 141 / 2000, 33 / 400],
        ds := [1209 / 10000000, 9679 / 10000000, 24147 / 10000000, 8049 / 2500000, 9449 / 2000000, 16901 / 2500000, 90139 / 10000000],
        B' := 34503 / 100,
        cert := { m := 690, r := 3 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 9), .pdd (412 / 5) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 10), .pdd (356 / 5) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 8), .pdd (237) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 9), .pdd (194) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((5, 7), .pdd (652) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 8), .pdd (490) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 9), .dmax { m := 702, r := 0, t := 1 }),
        ((6, 6), .pdd (1740) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 7), .pdd (1140) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 8), .pdd (853) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 5), .pdd (6800) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 6), .pdd (3440) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((7, 7), .pdd (2240) { m := 732, r := 0, t := 1 } 366 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_m2_i0_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_mid2_fourteen_W_G (some B_mid1_fourteen_W_G) caps_14_w7_1 chain_14_G_m2_i0_r6 = true := by
  decide +kernel

def chain_14_G_m2_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000],
    B' := 9187 / 25,
    cert := { m := 734, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 6944600000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 9 / 400, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000],
        ds := [2889 / 10000000, 8679 / 5000000, 33321 / 10000000, 44429 / 10000000, 60743 / 10000000, 41517 / 5000000],
        B' := 1571 / 5,
        cert := { m := 628, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 10), .pdd (507 / 10) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 8), .pdd (183) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 9), .pdd (137) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 7), .pdd (592) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 8), .pdd (397) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 9), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((5, 6), .pdd (2130) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 7), .pdd (1200) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 8), .pdd (803) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 9), .dmax { m := 702, r := 0, t := 1 }),
        ((6, 5), .pdd (9780) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 6), .pdd (4010) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 7), .pdd (2260) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 8), .pdd (1520) { m := 732, r := 0, t := 1 } 366 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_m2_i0_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_mid2_fourteen_W_G (some B_mid1_fourteen_W_G) caps_14_w7_1 chain_14_G_m2_i0_r7 = true := by
  decide +kernel

def chain_14_G_m2_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000],
    B' := 35267 / 100,
    cert := { m := 705, r := 17 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 617180000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000],
        ds := [33 / 62500, 1921 / 1000000, 121 / 40000, 1081 / 250000, 3037 / 500000],
        B' := 6029 / 20,
        cert := { m := 602, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 9), .pdd (113 / 5) { m := 705, r := 0, t := 1 } 353 0 0 1),
        ((2, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 8), .pdd (611 / 10) { m := 705, r := 0, t := 1 } 353 0 0 1),
        ((3, 9), .pdd (263 / 5) { m := 705, r := 0, t := 1 } 353 0 0 1),
        ((3, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 7), .pdd (164) { m := 705, r := 0, t := 1 } 353 0 0 1),
        ((4, 8), .pdd (133) { m := 705, r := 0, t := 1 } 353 0 0 1),
        ((4, 9), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((5, 6), .pdd (454) { m := 705, r := 0, t := 1 } 353 0 0 1),
        ((5, 7), .pdd (332) { m := 705, r := 0, t := 1 } 353 0 0 1),
        ((5, 8), .pdd (269) { m := 705, r := 0, t := 1 } 353 0 0 1),
        ((5, 9), .dmax { m := 702, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_m2_i0_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_mid2_fourteen_W_G (some B_mid1_fourteen_W_G) caps_14_w7_1 chain_14_G_m2_i0_r8 = true := by
  decide +kernel

def chain_14_G_m2_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000],
    B' := 8802 / 25,
    cert := { m := 704, r := 4 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 414600000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 99 / 4000, 37 / 1000, 99 / 2000],
        ds := [33 / 62500, 1921 / 1000000, 121 / 40000, 1081 / 250000],
        B' := 7708 / 25,
        cert := { m := 616, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 9), .pdd (116 / 5) { m := 704, r := 0, t := 1 } 353 0 0 1),
        ((2, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 8), .pdd (627 / 10) { m := 704, r := 0, t := 1 } 353 0 0 1),
        ((3, 9), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 7), .pdd (169) { m := 704, r := 0, t := 1 } 353 0 0 1),
        ((4, 8), .pdd (136) { m := 704, r := 0, t := 1 } 353 0 0 1),
        ((4, 9), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 702, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_m2_i0_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_mid2_fourteen_W_G (some B_mid1_fourteen_W_G) caps_14_w7_1 chain_14_G_m2_i0_r9 = true := by
  decide +kernel

private def Wlo_14_G_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_14_G_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 7

private def capsOf_14_G_m2 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_14_w7_1

private def chainOf_14_G_m2 (iv : Fin 1) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_14_G_m2_i0_r4
  | _, 1 => chain_14_G_m2_i0_r5
  | _, 2 => chain_14_G_m2_i0_r6
  | _, 3 => chain_14_G_m2_i0_r7
  | _, 4 => chain_14_G_m2_i0_r8
  | _, _ => chain_14_G_m2_i0_r9

private def ivList_14_G_m2 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_fourteen_W_G_m2
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14)
    (hprime_divs : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fourteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 14 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_fourteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_fourteen_W_G primes_fourteen_W_G
    334 16 5 100 modulus_fourteen_W_G primes_fourteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_G.toFinset, q) = NQ_fourteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_G_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 14) (M := 128)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_fourteen_W_G) (Q := primes_fourteen_W_G.toFinset) (facs := facsBase14)
    (tab := GcdShiftGen.dmaxTable 14) (Mn := StagedCellsLow.sharpM_14)
    (B_mid := B_mid2_fourteen_W_G) (B_prior := (some B_mid1_fourteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_14_ok hdvd GcdShiftGen.checkDmaxTable_14_ok sharpM_14_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_fourteen_W_G_m1 hprev hgenum hprime_divs v hv hprim)
    ivList_14_G_m2 Wlo_14_G_m2 Whi_14_G_m2 capsOf_14_G_m2 (fun _ => Fin 6) chainOf_14_G_m2
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_14_G_m2], by norm_num [Wlo_14_G_m2]; linarith, by norm_num [Whi_14_G_m2]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_14 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_14_zero_3 a hra ha_le; omega
      · have hrow : effCapG_14 4 a ≤ 585 := effCapG_14_rowCap_4 a hra ha_le
        have hr_eq : (chainOf_14_G_m2 iv ⟨0, by omega⟩).r = 4 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_14_G_m2 iv ⟨0, by omega⟩).Dcell = 585 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 4),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 4) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 4) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_14 5 a ≤ 7605 := effCapG_14_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_14_G_m2 iv ⟨1, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_14_G_m2 iv ⟨1, by omega⟩).Dcell = 7605 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_14 6 a ≤ 98865 := effCapG_14_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_14_G_m2 iv ⟨2, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_14_G_m2 iv ⟨2, by omega⟩).Dcell = 98865 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_14 7 a ≤ 1285245 := effCapG_14_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_14_G_m2 iv ⟨3, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_14_G_m2 iv ⟨3, by omega⟩).Dcell = 1285245 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_14 8 a ≤ 33046166 := effCapG_14_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_14_G_m2 iv ⟨4, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_14_G_m2 iv ⟨4, by omega⟩).Dcell = 33046166 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_14 9 a ≤ 10604499373 := effCapG_14_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_14_G_m2 iv ⟨5, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_14_G_m2 iv ⟨5, by omega⟩).Dcell = 10604499373 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_14_G_m2 iv ⟨5, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_14_G_m2 iv ⟨5, by omega⟩).Dcell = 10604499373 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_14_G_m2 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_14_G_m2_i0_r4 from rfl]; dsimp only [chain_14_G_m2_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2609 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G_m2 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_14_G_m2_i0_r5 from rfl]; dsimp only [chain_14_G_m2_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1973 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G_m2 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_14_G_m2_i0_r6 from rfl]; dsimp only [chain_14_G_m2_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G_m2 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_14_G_m2_i0_r7 from rfl]; dsimp only [chain_14_G_m2_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G_m2 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_14_G_m2_i0_r8 from rfl]; dsimp only [chain_14_G_m2_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G_m2 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_14_G_m2_i0_r9 from rfl]; dsimp only [chain_14_G_m2_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_14_w7_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_G_m2, caps_14_w7_1] using hRle) (by simpa [capsOf_14_G_m2, caps_14_w7_1] using hcap_ne) s hs
      simpa [Whi_14_G_m2] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_14_G_m2_i0_r4_ok
      · exact chain_14_G_m2_i0_r5_ok
      · exact chain_14_G_m2_i0_r6_ok
      · exact chain_14_G_m2_i0_r7_ok
      · exact chain_14_G_m2_i0_r8_ok
      · exact chain_14_G_m2_i0_r9_ok

def B_mid3_fourteen_W_G : ℚ := 337

def chain_14_G_m3_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 4586400 / 2609,
  Dcell := 585,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 10122 / 25,
    cert := { m := 809, r := 19 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 1 / 50, 31 / 1000, 43 / 1000, 107 / 2000, 141 / 2000, 33 / 400, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 11791 / 10000000, 22437 / 10000000, 32589 / 10000000, 10863 / 2500000, 16901 / 2500000, 90139 / 10000000, 127737 / 10000000],
        B' := 7869 / 20,
        cert := { m := 786, r := 9 / 10, t := 6 }
      },
      closures := [
        ((3, 10), .pdd (957 / 100) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 11), .pdd (109 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 9), .pdd (91 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 10), .pdd (21) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 7), .pdd (149 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 8), .pdd (33) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 9), .pdd (373 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 7), .pdd (633 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 8), .pdd (70) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 6), .pdd (462 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 7), .pdd (103) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 5), .pdd (160) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 6), .pdd (177) { m := 702, r := 0, t := 1 } 351 0 0 1)
      ]
    },
    {
      lamPrev := 670990000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 47 / 2000, 81 / 2000, 107 / 2000, 141 / 2000, 3 / 40, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 2191 / 5000000, 8399 / 5000000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000],
        B' := 19373 / 50,
        cert := { m := 774, r := 23 / 25, t := 6 }
      },
      closures := [
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 10), .pdd (121 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 8), .pdd (183 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 9), .pdd (39 / 2) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 10), .pdd (43 / 2) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 7), .pdd (361 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 8), .pdd (371 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 9), .pdd (397 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 6), .pdd (62) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 7), .pdd (314 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 8), .pdd (323 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 5), .pdd (160) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 6), .pdd (155) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 7), .pdd (157) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 5), .pdd (247) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 6), .pdd (240) { m := 702, r := 0, t := 1 } 351 0 0 1)
      ]
    },
    {
      lamPrev := 285010000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 51 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 89 / 1000, 47 / 500, 217 / 2000],
        ds := [453 / 5000000, 2191 / 5000000, 20717 / 10000000, 32103 / 10000000, 10701 / 2500000, 57073 / 10000000, 38049 / 5000000, 20293 / 2000000, 135287 / 10000000],
        B' := 18957 / 50,
        cert := { m := 758, r := 7 / 25, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (127 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 10), .pdd (68 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 8), .pdd (233 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 9), .pdd (121 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 10), .pdd (261 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 5), .pdd (160) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 6), .pdd (144) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 7), .pdd (139) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((9, 4), .pdd (863) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((9, 5), .pdd (659) { m := 702, r := 0, t := 1 } 351 0 0 1)
      ]
    },
    {
      lamPrev := 86821000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 31 / 2000, 31 / 1000, 47 / 1000, 63 / 1000, 147 / 2000, 377 / 4000, 199 / 2000, 259 / 2000],
        ds := [453 / 5000000, 4351 / 5000000, 27883 / 10000000, 18589 / 5000000, 49571 / 10000000, 13219 / 2000000, 88127 / 10000000, 117503 / 10000000, 68693 / 2500000],
        B' := 9054 / 25,
        cert := { m := 724, r := 8 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (771 / 100) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 9), .pdd (143 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 10), .pdd (149 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 7), .pdd (59 / 2) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 8), .pdd (277 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 9), .pdd (277 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((5, 6), .pdd (308 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 7), .pdd (277 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 8), .pdd (261 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 9), .pdd (52) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 5), .pdd (159) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 6), .pdd (131) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 7), .pdd (118) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 8), .pdd (111) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 5), .pdd (248) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 6), .pdd (204) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 7), .pdd (183) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 4), .pdd (870) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 5), .pdd (574) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 6), .pdd (471) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((9, 4), .pdd (1020) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((9, 5), .pdd (676) { m := 702, r := 0, t := 1 } 351 0 0 1)
      ]
    },
    {
      lamPrev := 7678200000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 47 / 2000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000],
        ds := [1959 / 10000000, 20127 / 10000000, 32533 / 10000000, 21689 / 5000000, 297 / 50000, 99 / 12500, 105601 / 10000000, 70401 / 5000000, 23467 / 1250000],
        B' := 34633 / 100,
        cert := { m := 692, r := 33 / 50, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 10), .pdd (999 / 100) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 11), .pdd (989 / 100) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 8), .pdd (25) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 9), .pdd (229 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 10), .pdd (112 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 7), .pdd (641 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 8), .pdd (271 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 9), .pdd (249 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((6, 5), .pdd (465) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 6), .pdd (313) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 7), .pdd (244) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 8), .pdd (207) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 4), .pdd (2690) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 5), .pdd (1320) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 6), .pdd (888) { m := 702, r := 0, t := 1 } 351 0 0 1)
      ]
    },
    {
      lamPrev := 800600000000000000000000,
      nextRow := {
        Rs := [21 / 2000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000],
        ds := [4409 / 10000000, 2009 / 1000000, 15127 / 5000000, 8649 / 2000000, 60743 / 10000000, 41517 / 5000000, 28377 / 2500000, 155421 / 10000000, 1347 / 62500],
        B' := 6771 / 20,
        cert := { m := 677, r := 1 / 10, t := 2 }
      },
      closures := [
        ((1, 12), .pdd (417 / 100) { m := 692, r := 3 / 5, t := 2 } 347 2 33 100),
        ((1, 13), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 9), .pdd (52 / 5) { m := 692, r := 0, t := 1 } 347 0 0 1),
        ((2, 10), .pdd (51 / 5) { m := 692, r := 0, t := 1 } 347 0 0 1),
        ((2, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((9, 3), .pdd (15400) { m := 692, r := 0, t := 1 } 347 0 0 1),
        ((9, 4), .pdd (3850) { m := 692, r := 0, t := 1 } 347 0 0 1),
        ((9, 5), .pdd (2000) { m := 692, r := 0, t := 1 } 347 0 0 1)
      ]
    },
    {
      lamPrev := 263240000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8303 / 1000000, 227 / 20000, 7771 / 500000, 1347 / 62500],
        B' := 33679 / 100,
        cert := { m := 673, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (237 / 100) { m := 677, r := 0, t := 1 } 339 0 0 1),
        ((1, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 674, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_m3_i0_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_mid3_fourteen_W_G (some B_mid2_fourteen_W_G) caps_14_w7_1 chain_14_G_m3_i0_r4 = true := by
  decide +kernel

def chain_14_G_m3_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 1973,
  Dcell := 7605,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 19809 / 50,
    cert := { m := 792, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 47 / 2000, 19 / 500, 107 / 2000, 129 / 2000, 141 / 2000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 8399 / 5000000, 27261 / 10000000, 36349 / 10000000, 24233 / 5000000, 32311 / 5000000, 77307 / 5000000],
        B' := 18601 / 50,
        cert := { m := 744, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 12), .pdd (633 / 100) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 10), .pdd (58 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 8), .pdd (91 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 9), .pdd (102 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 10), .pdd (113 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 7), .pdd (149 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 8), .pdd (339 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 9), .pdd (38) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 6), .pdd (581 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 7), .pdd (125 / 2) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 8), .pdd (711 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 6), .pdd (140) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 7), .pdd (151) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 5), .pdd (183) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 6), .pdd (187) { m := 702, r := 0, t := 1 } 351 0 0 1)
      ]
    },
    {
      lamPrev := 23766000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 17 / 500, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000],
        ds := [453 / 5000000, 10651 / 10000000, 8669 / 2500000, 11891 / 2500000, 63419 / 10000000, 84559 / 10000000, 28377 / 2500000, 155421 / 10000000],
        B' := 17253 / 50,
        cert := { m := 690, r := 3 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (477 / 50) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 8), .pdd (91 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 9), .pdd (91 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 10), .pdd (183 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 7), .pdd (37) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 8), .pdd (181 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 9), .pdd (361 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((5, 6), .pdd (426 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 7), .pdd (749 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 8), .pdd (366 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 9), .pdd (73) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 5), .pdd (209) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 6), .pdd (161) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 7), .pdd (141) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 8), .pdd (138) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 5), .pdd (366) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 6), .pdd (282) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 7), .pdd (248) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 4), .pdd (990) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 5), .pdd (593) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 6), .pdd (456) { m := 702, r := 0, t := 1 } 351 0 0 1)
      ]
    },
    {
      lamPrev := 505080000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000],
        ds := [33 / 62500, 1921 / 1000000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8303 / 1000000, 227 / 20000, 7771 / 500000],
        B' := 6613 / 20,
        cert := { m := 661, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 9), .pdd (10) { m := 690, r := 0, t := 1 } 346 0 0 1),
        ((2, 10), .pdd (979 / 100) { m := 690, r := 0, t := 1 } 346 0 0 1),
        ((2, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 8), .pdd (241 / 10) { m := 690, r := 0, t := 1 } 346 0 0 1),
        ((3, 9), .pdd (116 / 5) { m := 690, r := 0, t := 1 } 346 0 0 1),
        ((3, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_m3_i0_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_mid3_fourteen_W_G (some B_mid2_fourteen_W_G) caps_14_w7_1 chain_14_G_m3_i0_r5 = true := by
  decide +kernel

def chain_14_G_m3_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000],
    B' := 19181 / 50,
    cert := { m := 767, r := 6 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 93567000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 3 / 200, 31 / 1000, 41 / 1000, 27 / 500, 141 / 2000, 23 / 250],
        ds := [453 / 5000000, 2023 / 2500000, 24957 / 10000000, 8319 / 2500000, 9879 / 2000000, 82161 / 10000000, 17467 / 1250000],
        B' := 3431 / 10,
        cert := { m := 686, r := 1 / 5, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (759 / 100) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 9), .pdd (68 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 10), .pdd (143 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 8), .pdd (61 / 2) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 9), .pdd (319 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((5, 6), .pdd (291 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 7), .pdd (597 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 8), .pdd (621 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 9), .pdd (65) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 6), .pdd (103) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 7), .pdd (106) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 8), .pdd (110) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 5), .pdd (159) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 6), .pdd (156) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 7), .pdd (160) { m := 702, r := 0, t := 1 } 351 0 0 1)
      ]
    },
    {
      lamPrev := 286340000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8303 / 1000000, 227 / 20000],
        B' := 6413 / 20,
        cert := { m := 641, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (177 / 50) { m := 686, r := 0, t := 1 } 344 1 9 10),
        ((1, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 9), .pdd (909 / 100) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((2, 10), .pdd (901 / 100) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((2, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 8), .pdd (108 / 5) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((3, 9), .pdd (211 / 10) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((3, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 7), .pdd (489 / 10) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((4, 8), .pdd (469 / 10) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((4, 9), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((5, 6), .pdd (107) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((5, 7), .pdd (989 / 10) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((5, 8), .pdd (474 / 5) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((5, 9), .dmax { m := 674, r := 0, t := 1 }),
        ((6, 5), .pdd (233) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((6, 6), .pdd (202) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((6, 7), .pdd (187) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((6, 8), .pdd (179) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((7, 5), .pdd (408) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((7, 6), .pdd (353) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((7, 7), .pdd (327) { m := 686, r := 0, t := 1 } 344 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_m3_i0_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_mid3_fourteen_W_G (some B_mid2_fourteen_W_G) caps_14_w7_1 chain_14_G_m3_i0_r6 = true := by
  decide +kernel

def chain_14_G_m3_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000],
    B' := 9187 / 25,
    cert := { m := 734, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 6944600000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 47 / 2000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000],
        ds := [1959 / 10000000, 20127 / 10000000, 32533 / 10000000, 21689 / 5000000, 60743 / 10000000, 41517 / 5000000],
        B' := 31621 / 100,
        cert := { m := 632, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 10), .pdd (987 / 100) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 11), .pdd (489 / 50) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 8), .pdd (118 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 9), .pdd (113 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 10), .pdd (221 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 7), .pdd (55) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 8), .pdd (256 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 9), .pdd (491 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((5, 6), .pdd (126) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 7), .pdd (111) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 8), .pdd (104) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 9), .dmax { m := 674, r := 0, t := 1 }),
        ((6, 5), .pdd (299) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 6), .pdd (238) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 7), .pdd (210) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 8), .pdd (195) { m := 702, r := 0, t := 1 } 351 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_m3_i0_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_mid3_fourteen_W_G (some B_mid2_fourteen_W_G) caps_14_w7_1 chain_14_G_m3_i0_r7 = true := by
  decide +kernel

def chain_14_G_m3_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000],
    B' := 35267 / 100,
    cert := { m := 705, r := 17 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 617180000000000000000000,
      nextRow := {
        Rs := [21 / 2000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000],
        ds := [4409 / 10000000, 2009 / 1000000, 15127 / 5000000, 8649 / 2000000, 60743 / 10000000],
        B' := 1512 / 5,
        cert := { m := 604, r := 4 / 5, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 9), .pdd (37 / 2) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 10), .pdd (17) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 8), .pdd (487 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 9), .pdd (431 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 7), .pdd (126) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 8), .pdd (106) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 9), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((5, 6), .pdd (332) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 7), .pdd (255) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 8), .pdd (214) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 9), .dmax { m := 674, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_m3_i0_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_mid3_fourteen_W_G (some B_mid2_fourteen_W_G) caps_14_w7_1 chain_14_G_m3_i0_r8 = true := by
  decide +kernel

def chain_14_G_m3_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 1 / 2,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000],
    B' := 8802 / 25,
    cert := { m := 704, r := 4 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 414600000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 99 / 4000, 37 / 1000, 99 / 2000],
        ds := [33 / 62500, 1921 / 1000000, 121 / 40000, 1081 / 250000],
        B' := 7708 / 25,
        cert := { m := 616, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 9), .pdd (102 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 10), .pdd (37 / 2) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 8), .pdd (541 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 9), .pdd (473 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 7), .pdd (142) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 8), .pdd (118) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 9), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 674, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_m3_i0_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_mid3_fourteen_W_G (some B_mid2_fourteen_W_G) caps_14_w7_1 chain_14_G_m3_i0_r9 = true := by
  decide +kernel

private def Wlo_14_G_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_14_G_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 7

private def capsOf_14_G_m3 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_14_w7_1

private def chainOf_14_G_m3 (iv : Fin 1) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_14_G_m3_i0_r4
  | _, 1 => chain_14_G_m3_i0_r5
  | _, 2 => chain_14_G_m3_i0_r6
  | _, 3 => chain_14_G_m3_i0_r7
  | _, 4 => chain_14_G_m3_i0_r8
  | _, _ => chain_14_G_m3_i0_r9

private def ivList_14_G_m3 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_fourteen_W_G_m3
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14)
    (hprime_divs : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fourteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 14 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid3_fourteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_fourteen_W_G primes_fourteen_W_G
    334 16 5 100 modulus_fourteen_W_G primes_fourteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_G.toFinset, q) = NQ_fourteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_G_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 14) (M := 128)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_fourteen_W_G) (Q := primes_fourteen_W_G.toFinset) (facs := facsBase14)
    (tab := GcdShiftGen.dmaxTable 14) (Mn := StagedCellsLow.sharpM_14)
    (B_mid := B_mid3_fourteen_W_G) (B_prior := (some B_mid2_fourteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_14_ok hdvd GcdShiftGen.checkDmaxTable_14_ok sharpM_14_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_fourteen_W_G_m2 hprev hgenum hprime_divs v hv hprim)
    ivList_14_G_m3 Wlo_14_G_m3 Whi_14_G_m3 capsOf_14_G_m3 (fun _ => Fin 6) chainOf_14_G_m3
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_14_G_m3], by norm_num [Wlo_14_G_m3]; linarith, by norm_num [Whi_14_G_m3]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_14 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_14_zero_3 a hra ha_le; omega
      · have hrow : effCapG_14 4 a ≤ 585 := effCapG_14_rowCap_4 a hra ha_le
        have hr_eq : (chainOf_14_G_m3 iv ⟨0, by omega⟩).r = 4 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_14_G_m3 iv ⟨0, by omega⟩).Dcell = 585 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 4),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 4) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 4) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_14 5 a ≤ 7605 := effCapG_14_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_14_G_m3 iv ⟨1, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_14_G_m3 iv ⟨1, by omega⟩).Dcell = 7605 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_14 6 a ≤ 98865 := effCapG_14_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_14_G_m3 iv ⟨2, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_14_G_m3 iv ⟨2, by omega⟩).Dcell = 98865 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_14 7 a ≤ 1285245 := effCapG_14_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_14_G_m3 iv ⟨3, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_14_G_m3 iv ⟨3, by omega⟩).Dcell = 1285245 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_14 8 a ≤ 33046166 := effCapG_14_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_14_G_m3 iv ⟨4, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_14_G_m3 iv ⟨4, by omega⟩).Dcell = 33046166 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_14 9 a ≤ 10604499373 := effCapG_14_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_14_G_m3 iv ⟨5, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_14_G_m3 iv ⟨5, by omega⟩).Dcell = 10604499373 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_14_G_m3 iv ⟨5, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_14_G_m3 iv ⟨5, by omega⟩).Dcell = 10604499373 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_14_G_m3 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_14_G_m3_i0_r4 from rfl]; dsimp only [chain_14_G_m3_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2609 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G_m3 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_14_G_m3_i0_r5 from rfl]; dsimp only [chain_14_G_m3_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1973 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G_m3 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_14_G_m3_i0_r6 from rfl]; dsimp only [chain_14_G_m3_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G_m3 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_14_G_m3_i0_r7 from rfl]; dsimp only [chain_14_G_m3_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G_m3 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_14_G_m3_i0_r8 from rfl]; dsimp only [chain_14_G_m3_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G_m3 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_14_G_m3_i0_r9 from rfl]; dsimp only [chain_14_G_m3_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_14_w7_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_G_m3, caps_14_w7_1] using hRle) (by simpa [capsOf_14_G_m3, caps_14_w7_1] using hcap_ne) s hs
      simpa [Whi_14_G_m3] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_14_G_m3_i0_r4_ok
      · exact chain_14_G_m3_i0_r5_ok
      · exact chain_14_G_m3_i0_r6_ok
      · exact chain_14_G_m3_i0_r7_ok
      · exact chain_14_G_m3_i0_r8_ok
      · exact chain_14_G_m3_i0_r9_ok

def caps_14_w17_8_pairs : List (ℕ × ℕ) :=
  [(1, 80), (99, 4000), (37, 1000), (1, 20), (13, 200), (327, 4000), (1, 10), (121, 1000), (29, 200), (87, 500), (21, 100), (207, 800), (0, 1)]
def caps_14_w17_8 : List ℚ := ratCapsToList caps_14_w17_8_pairs
theorem caps_14_w17_8_ok : checkRatCapsNat 14 128 17 8 caps_14_w17_8_pairs = true := by
  decide +kernel

def chain_14_G_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 4586400 / 2609,
  Dcell := 585,
  W_lo := 1 / 2,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 10122 / 25,
    cert := { m := 809, r := 19 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 21 / 1000, 31 / 1000, 23 / 500, 57 / 1000, 141 / 2000, 9 / 100, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 1343 / 1000000, 20797 / 10000000, 18747 / 5000000, 6249 / 1250000, 66657 / 10000000, 22219 / 2500000, 59251 / 5000000],
        B' := 39183 / 100,
        cert := { m := 783, r := 33 / 50, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (203 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .pdd (133 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (339 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (117 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (289 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (433 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (154 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (89 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (151 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (181 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (331 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (56 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (121 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (199 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 532380000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 47 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 87 / 1000, 47 / 500, 219 / 2000],
        ds := [453 / 5000000, 2191 / 5000000, 8399 / 5000000, 6603 / 2000000, 44021 / 10000000, 11739 / 2000000, 3913 / 500000, 104347 / 10000000, 13913 / 1000000],
        B' := 15177 / 40,
        cert := { m := 758, r := 17 / 20, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (199 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (71 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 8), .pdd (57 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (19 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (499 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (213 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (589 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (393 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (122 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (371 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (51 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (423 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (129 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (107 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (189 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (809 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (91 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 90508000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 33 / 2000, 31 / 1000, 1 / 20, 13 / 200, 327 / 4000, 47 / 500, 229 / 2000, 259 / 2000],
        ds := [453 / 5000000, 9981 / 10000000, 27547 / 10000000, 45633 / 10000000, 15211 / 2500000, 40563 / 5000000, 108169 / 10000000, 72113 / 5000000, 96151 / 5000000],
        B' := 35661 / 100,
        cert := { m := 713, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (47 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 9), .pdd (131 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (29 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (371 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (467 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (146 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 6), .pdd (411 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (141 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (36 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (453 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (241 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (737 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (101 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (129 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (189 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (72 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (99 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (81 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (147 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (112 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (141 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (128 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 3475300000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 99 / 4000, 37 / 1000, 1 / 20, 13 / 200, 327 / 4000, 1 / 10, 121 / 1000, 29 / 200],
        ds := [1959 / 10000000, 1127 / 500000, 15127 / 5000000, 9047 / 2000000, 68993 / 10000000, 12289 / 1250000, 16583 / 1250000, 185621 / 10000000, 127667 / 5000000],
        B' := 33751 / 100,
        cert := { m := 675, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 13), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 9), .pdd (57 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (261 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (293 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (47 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (529 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (303 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((7, 4), .pdd (33) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (401 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (47) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (533 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (511 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (62) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (363 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 3), .pdd (599 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (364 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (442 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 227000000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 1 / 20, 13 / 200, 327 / 4000, 1 / 10, 121 / 1000, 29 / 200],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 4523 / 1000000, 6899 / 1000000, 9831 / 1000000, 6633 / 500000, 9281 / 500000, 25533 / 1000000],
        B' := 8272 / 25,
        cert := { m := 661, r := 19 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (211 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i0_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w17_8 chain_14_G_i0_r4 = true := by
  decide +kernel

def chain_14_G_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 1973,
  Dcell := 7605,
  W_lo := 1 / 2,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 15847 / 40,
    cert := { m := 792, r := 7 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 47 / 2000, 81 / 2000, 107 / 2000, 7 / 100, 147 / 2000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 8399 / 5000000, 29927 / 10000000, 39903 / 10000000, 10641 / 2000000, 70941 / 10000000, 17167 / 1250000],
        B' := 9256 / 25,
        cert := { m := 740, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (46 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (129 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 8), .pdd (123 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (87 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (231 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (13 / 4) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (501 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (707 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (351 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (287 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (177 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (453 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (74 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (353 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (67 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 18423000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 39 / 2000, 37 / 1000, 1 / 20, 13 / 200, 327 / 4000, 1 / 10, 121 / 1000],
        ds := [453 / 5000000, 14301 / 10000000, 18167 / 5000000, 24223 / 5000000, 68993 / 10000000, 12289 / 1250000, 16583 / 1250000, 185621 / 10000000],
        B' := 67713 / 200,
        cert := { m := 677, r := 13 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (101 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (133 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (331 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (199 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (87 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (57 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (71 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((5, 6), .pdd (641 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (169 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (111 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (69 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (411 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (23 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (76 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (199 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (437 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (69 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (97 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (51 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (27 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (107 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (299 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 199640000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 1 / 20, 13 / 200, 327 / 4000, 1 / 10, 121 / 1000],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 4523 / 1000000, 6899 / 1000000, 9831 / 1000000, 6633 / 500000, 9281 / 500000],
        B' := 65023 / 200,
        cert := { m := 650, r := 23 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (43 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 9), .pdd (489 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (259 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i0_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w17_8 chain_14_G_i0_r5 = true := by
  decide +kernel

def chain_14_G_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 1 / 2,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000],
    B' := 19181 / 50,
    cert := { m := 767, r := 6 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 93567000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 31 / 2000, 31 / 1000, 89 / 2000, 119 / 2000, 141 / 2000, 47 / 500],
        ds := [453 / 5000000, 4351 / 5000000, 28827 / 10000000, 9751 / 2500000, 26003 / 5000000, 34671 / 5000000, 77307 / 5000000],
        B' := 68117 / 200,
        cert := { m := 681, r := 17 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (191 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 9), .pdd (253 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (159 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (57 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (201 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (53 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (333 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 6), .pdd (88 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (549 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (387 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (51 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (369 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (23 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (81 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (583 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (53 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (33 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 200030000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 1 / 20, 13 / 200, 327 / 4000, 1 / 10],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 4523 / 1000000, 6899 / 1000000, 9831 / 1000000, 6633 / 500000],
        B' := 31717 / 100,
        cert := { m := 634, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (213 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 9), .pdd (241 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (128 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (21 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (56 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (104 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (112 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((5, 6), .pdd (371 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (202 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (218 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 666, r := 0, t := 1 }),
        ((6, 5), .pdd (121 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (333 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (145 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (391 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (103) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (102) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (112) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (122) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i0_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w17_8 chain_14_G_i0_r6 = true := by
  decide +kernel

def chain_14_G_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 1 / 2,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000],
    B' := 9187 / 25,
    cert := { m := 734, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 6944600000000000000000000,
      nextRow := {
        Rs := [3 / 500, 47 / 2000, 37 / 1000, 1 / 20, 13 / 200, 327 / 4000],
        ds := [1439 / 10000000, 20647 / 10000000, 16333 / 5000000, 9047 / 2000000, 68993 / 10000000, 12289 / 1250000],
        B' := 63159 / 200,
        cert := { m := 631, r := 59 / 100, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 666, r := 2 / 5, t := 2 }),
        ((2, 10), .pdd (11 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (63 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (87 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (421 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (493 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (591 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (373 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (901 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((5, 6), .pdd (171 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (23 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (29 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 666, r := 0, t := 1 }),
        ((6, 5), .pdd (52 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (153 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (103 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (26) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i0_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w17_8 chain_14_G_i0_r7 = true := by
  decide +kernel

def chain_14_G_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 1 / 2,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000],
    B' := 70533 / 200,
    cert := { m := 705, r := 33 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 617180000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 99 / 4000, 37 / 1000, 1 / 20, 13 / 200],
        ds := [33 / 62500, 1921 / 1000000, 121 / 40000, 4523 / 1000000, 6899 / 1000000],
        B' := 7506 / 25,
        cert := { m := 600, r := 12 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (9 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 9), .pdd (69 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (379 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (36 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (401 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (68 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (77 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((5, 6), .pdd (45 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (263 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (299 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 666, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i0_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w17_8 chain_14_G_i0_r8 = true := by
  decide +kernel

def chain_14_G_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 1 / 2,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000],
    B' := 14083 / 40,
    cert := { m := 704, r := 3 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 414600000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 99 / 4000, 37 / 1000, 1 / 20],
        ds := [33 / 62500, 1921 / 1000000, 121 / 40000, 4523 / 1000000],
        B' := 308,
        cert := { m := 616, r := 0, t := 1 }
      },
      closures := [
        ((1, 12), .pdd (193 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 9), .pdd (19 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (413 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (801 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (441 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (153 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (86 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 666, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i0_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w17_8 chain_14_G_i0_r9 = true := by
  decide +kernel

def chain_14_G_i1_r4 : WIntervalChainRat := {
  r := 4,
  X := 936000 / 703,
  Dcell := 585,
  W_lo := 17 / 8,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 80587 / 200,
    cert := { m := 805, r := 87 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 21 / 1000, 31 / 1000, 23 / 500, 57 / 1000, 141 / 2000, 9 / 100, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 1343 / 1000000, 20797 / 10000000, 18747 / 5000000, 6249 / 1250000, 66657 / 10000000, 22219 / 2500000, 59251 / 5000000],
        B' := 77977 / 200,
        cert := { m := 779, r := 77 / 100, t := 6 }
      },
      closures := [
        ((3, 10), .pdd (203 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .pdd (133 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (339 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (117 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (289 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (433 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (154 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (89 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (151 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (181 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (331 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (56 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (121 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (199 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 532380000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 47 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 87 / 1000, 47 / 500, 219 / 2000],
        ds := [453 / 5000000, 2191 / 5000000, 8399 / 5000000, 6603 / 2000000, 44021 / 10000000, 11739 / 2000000, 3913 / 500000, 104347 / 10000000, 13913 / 1000000],
        B' := 9437 / 25,
        cert := { m := 754, r := 24 / 25, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (199 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (71 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 8), .pdd (57 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (19 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (499 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (213 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (589 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (393 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (122 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (371 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (51 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (423 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (129 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (107 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (189 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (809 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (91 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 90508000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 33 / 2000, 31 / 1000, 99 / 2000, 63 / 1000, 39 / 500, 47 / 500, 229 / 2000, 259 / 2000],
        ds := [453 / 5000000, 9981 / 10000000, 27547 / 10000000, 45633 / 10000000, 15211 / 2500000, 40563 / 5000000, 108169 / 10000000, 72113 / 5000000, 96151 / 5000000],
        B' := 70933 / 200,
        cert := { m := 709, r := 33 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (47 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 9), .pdd (131 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (147 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (94 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (473 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (148 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 6), .pdd (217 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (119 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (761 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (957 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (133 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (813 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (56 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (143 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (189 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (72 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (99 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (81 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (147 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (112 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (141 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (128 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 3475300000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 39 / 500, 191 / 2000, 461 / 4000, 277 / 2000],
        ds := [1959 / 10000000, 1127 / 500000, 15127 / 5000000, 8649 / 2000000, 60743 / 10000000, 84591 / 10000000, 121437 / 10000000, 6659 / 400000, 235963 / 10000000],
        B' := 67951 / 200,
        cert := { m := 679, r := 51 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 9), .pdd (57 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (261 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (293 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (47 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (529 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (303 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((7, 4), .pdd (37) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (449 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (263 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (298 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (117 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (711 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (416 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 3), .pdd (346 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (421 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (102) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 413130000000000000000000,
      nextRow := {
        Rs := [3 / 250, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 39 / 500, 191 / 2000, 461 / 4000, 277 / 2000],
        ds := [23 / 40000, 937 / 500000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8459 / 1000000, 12143 / 1000000, 16647 / 1000000, 5899 / 250000],
        B' := 66703 / 200,
        cert := { m := 667, r := 3 / 100, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (47 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 169370000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 39 / 500, 191 / 2000, 461 / 4000, 277 / 2000],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8459 / 1000000, 12143 / 1000000, 16647 / 1000000, 5899 / 250000],
        B' := 2665 / 8,
        cert := { m := 666, r := 1 / 4, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (161 / 100) { m := 667, r := 0, t := 1 } 334 0 0 1),
        ((1, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i1_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_4 chain_14_G_i1_r4 = true := by
  decide +kernel

def chain_14_G_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 3057600 / 107,
  Dcell := 7605,
  W_lo := 17 / 8,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 79157 / 200,
    cert := { m := 791, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 47 / 2000, 81 / 2000, 107 / 2000, 7 / 100, 147 / 2000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 8399 / 5000000, 29927 / 10000000, 39903 / 10000000, 10641 / 2000000, 70941 / 10000000, 17167 / 1250000],
        B' := 73969 / 200,
        cert := { m := 739, r := 69 / 100, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (46 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (129 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 8), .pdd (123 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (87 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (231 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (13 / 4) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (501 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (707 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (351 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (287 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (177 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (453 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (74 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (353 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (67 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 18423000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 39 / 2000, 37 / 1000, 99 / 2000, 63 / 1000, 39 / 500, 191 / 2000, 461 / 4000],
        ds := [453 / 5000000, 14301 / 10000000, 34913 / 10000000, 46551 / 10000000, 62069 / 10000000, 84591 / 10000000, 121437 / 10000000, 6659 / 400000],
        B' := 68381 / 200,
        cert := { m := 683, r := 81 / 100, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (101 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (133 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (331 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (199 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (441 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (289 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (36 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((5, 6), .pdd (677 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (223 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (117 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (73 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (907 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (127 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (167 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (219 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (979 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (31 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (217 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (143 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (31 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (49 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (343 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 340250000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 39 / 500, 191 / 2000, 461 / 4000],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8459 / 1000000, 12143 / 1000000, 16647 / 1000000],
        B' := 65673 / 200,
        cert := { m := 656, r := 73 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (191 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (203 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 9), .pdd (423 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (91 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i1_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_4 chain_14_G_i1_r5 = true := by
  decide +kernel

def chain_14_G_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 17 / 8,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000],
    B' := 19181 / 50,
    cert := { m := 767, r := 6 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 93567000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 31 / 2000, 31 / 1000, 89 / 2000, 119 / 2000, 141 / 2000, 47 / 500],
        ds := [453 / 5000000, 4351 / 5000000, 28827 / 10000000, 9751 / 2500000, 26003 / 5000000, 34671 / 5000000, 77307 / 5000000],
        B' := 68117 / 200,
        cert := { m := 681, r := 17 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (191 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 9), .pdd (253 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (159 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (57 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (201 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (53 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (333 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 6), .pdd (88 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (549 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (387 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (51 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (369 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (23 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (81 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (583 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (53 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (33 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 200030000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 39 / 500, 191 / 2000],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8459 / 1000000, 12143 / 1000000],
        B' := 6401 / 20,
        cert := { m := 640, r := 1 / 10, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (213 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 9), .pdd (241 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (128 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (21 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (56 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (211 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (114 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((5, 6), .pdd (196 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (427 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (46) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 666, r := 0, t := 1 }),
        ((6, 5), .pdd (334 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (147 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (80) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (863 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (115) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (114) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (126) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (137) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i1_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_4 chain_14_G_i1_r6 = true := by
  decide +kernel

def chain_14_G_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 17 / 8,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000],
    B' := 9187 / 25,
    cert := { m := 734, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 6944600000000000000000000,
      nextRow := {
        Rs := [3 / 500, 47 / 2000, 37 / 1000, 99 / 2000, 63 / 1000, 39 / 500],
        ds := [1439 / 10000000, 20647 / 10000000, 32533 / 10000000, 21689 / 5000000, 60743 / 10000000, 84591 / 10000000],
        B' := 15903 / 50,
        cert := { m := 636, r := 3 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 666, r := 2 / 5, t := 2 }),
        ((2, 10), .pdd (11 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (63 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (87 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (421 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (493 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (6) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (757 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (457 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((5, 6), .pdd (903 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (121 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (153 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 666, r := 0, t := 1 }),
        ((6, 5), .pdd (23 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (169 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (227 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (287 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i1_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_4 chain_14_G_i1_r7 = true := by
  decide +kernel

def chain_14_G_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 17 / 8,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000],
    B' := 70533 / 200,
    cert := { m := 705, r := 33 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 617180000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000],
        ds := [33 / 62500, 1921 / 1000000, 121 / 40000, 1081 / 250000, 3037 / 500000],
        B' := 60289 / 200,
        cert := { m := 602, r := 89 / 100, t := 6 }
      },
      closures := [
        ((1, 12), .pdd (9 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 9), .pdd (69 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (379 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (36 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (401 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (69 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (78 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((5, 6), .pdd (119 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (139 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (158 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 666, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i1_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_4 chain_14_G_i1_r8 = true := by
  decide +kernel

def chain_14_G_i1_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 17 / 8,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000],
    B' := 14083 / 40,
    cert := { m := 704, r := 3 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 414600000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 99 / 4000, 37 / 1000, 99 / 2000],
        ds := [33 / 62500, 1921 / 1000000, 121 / 40000, 1081 / 250000],
        B' := 61663 / 200,
        cert := { m := 616, r := 63 / 100, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (193 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 9), .pdd (19 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (413 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (801 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (441 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (31 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (87 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 666, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i1_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_4 chain_14_G_i1_r9 = true := by
  decide +kernel

def chain_14_G_i2_r4 : WIntervalChainRat := {
  r := 4,
  X := 254800 / 569,
  Dcell := 585,
  W_lo := 15 / 4,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 79061 / 200,
    cert := { m := 790, r := 61 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 21 / 1000, 31 / 1000, 23 / 500, 57 / 1000, 141 / 2000, 9 / 100, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 1343 / 1000000, 20797 / 10000000, 18747 / 5000000, 6249 / 1250000, 66657 / 10000000, 22219 / 2500000, 59251 / 5000000],
        B' := 76451 / 200,
        cert := { m := 764, r := 51 / 100, t := 6 }
      },
      closures := [
        ((3, 10), .pdd (203 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .pdd (133 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (339 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (117 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (289 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (433 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (154 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (89 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (151 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (181 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (331 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (56 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (121 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (199 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 532380000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 47 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 87 / 1000, 47 / 500, 219 / 2000],
        ds := [453 / 5000000, 2191 / 5000000, 8399 / 5000000, 6603 / 2000000, 44021 / 10000000, 11739 / 2000000, 3913 / 500000, 104347 / 10000000, 13913 / 1000000],
        B' := 73971 / 200,
        cert := { m := 739, r := 71 / 100, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (199 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (71 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 8), .pdd (57 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (19 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (499 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (213 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (589 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (393 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (122 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (371 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (51 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (423 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (129 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (107 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (189 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (809 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (91 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 90508000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 33 / 2000, 31 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 259 / 2000],
        ds := [453 / 5000000, 9981 / 10000000, 27547 / 10000000, 45633 / 10000000, 15211 / 2500000, 40563 / 5000000, 108169 / 10000000, 72113 / 5000000, 96151 / 5000000],
        B' := 69407 / 200,
        cert := { m := 694, r := 7 / 100, t := 2 }
      },
      closures := [
        ((2, 11), .pdd (47 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 9), .pdd (131 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (147 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (94 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (473 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (148 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 6), .pdd (217 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (119 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (761 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (957 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (134 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (409 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (56 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (72 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (939 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (143 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (197 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (42 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (76 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (116 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (141 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (128 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 3475300000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000],
        ds := [1959 / 10000000, 1127 / 500000, 15127 / 5000000, 8649 / 2000000, 60743 / 10000000, 41517 / 5000000, 28377 / 2500000, 155421 / 10000000, 1347 / 62500],
        B' := 66769 / 200,
        cert := { m := 667, r := 69 / 100, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 9), .pdd (57 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (261 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (293 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (47 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (529 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (303 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((9, 3), .pdd (151 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (459 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (111) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 528050000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000, 539 / 4000],
        ds := [33 / 62500, 1921 / 1000000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8303 / 1000000, 227 / 20000, 7771 / 500000, 1347 / 62500],
        B' := 13121 / 40,
        cert := { m := 656, r := 1 / 20, t := 2 }
      },
      closures := [
        ((1, 12), .pdd (73 / 50) { m := 667, r := 0, t := 1 } 334 0 0 1),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i2_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w7_1 chain_14_G_i2_r4 = true := by
  decide +kernel

def chain_14_G_i2_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 5123,
  Dcell := 7605,
  W_lo := 15 / 4,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 77899 / 200,
    cert := { m := 778, r := 99 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 47 / 2000, 81 / 2000, 107 / 2000, 7 / 100, 147 / 2000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 8399 / 5000000, 29927 / 10000000, 39903 / 10000000, 10641 / 2000000, 70941 / 10000000, 17167 / 1250000],
        B' := 9089 / 25,
        cert := { m := 727, r := 3 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (46 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (129 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 8), .pdd (123 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (87 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (231 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (13 / 4) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (501 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (707 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (351 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (287 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (177 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (453 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (74 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (353 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (67 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 18423000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 39 / 2000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000],
        ds := [453 / 5000000, 14301 / 10000000, 34913 / 10000000, 46551 / 10000000, 62069 / 10000000, 41517 / 5000000, 28377 / 2500000, 155421 / 10000000],
        B' := 3367 / 10,
        cert := { m := 673, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (101 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (133 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (331 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (199 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (441 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (289 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (36 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((5, 6), .pdd (677 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (223 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (117 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (73 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (913 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (64 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (84 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (221 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (16) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (112 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (59 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (82 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (259 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (181 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 397220000000000000000000,
      nextRow := {
        Rs := [3 / 250, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000, 113 / 1000],
        ds := [23 / 40000, 937 / 500000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8303 / 1000000, 227 / 20000, 7771 / 500000],
        B' := 64709 / 200,
        cert := { m := 647, r := 9 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (91 / 50) { m := 673, r := 2 / 5, t := 2 } 337 2 15 100),
        ((1, 12), .pdd (39 / 20) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 9), .pdd (391 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (106 / 25) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i2_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w7_1 chain_14_G_i2_r5 = true := by
  decide +kernel

def chain_14_G_i2_r6 : WIntervalChainRat := {
  r := 6,
  X := 968877000 / 3203,
  Dcell := 98865,
  W_lo := 15 / 4,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000],
    B' := 75957 / 200,
    cert := { m := 759, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 93567000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 31 / 2000, 31 / 1000, 89 / 2000, 119 / 2000, 141 / 2000, 377 / 4000],
        ds := [453 / 5000000, 4351 / 5000000, 28827 / 10000000, 9751 / 2500000, 26003 / 5000000, 34671 / 5000000, 9781 / 625000],
        B' := 67333 / 200,
        cert := { m := 673, r := 33 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (191 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 9), .pdd (253 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (159 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (57 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (201 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (53 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (333 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 6), .pdd (88 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (549 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (387 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (51 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (369 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (23 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (81 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (579 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (21 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (82 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 197630000000000000000000,
      nextRow := {
        Rs := [1 / 80, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000, 377 / 4000],
        ds := [39 / 62500, 73 / 40000, 121 / 40000, 1081 / 250000, 3037 / 500000, 8303 / 1000000, 227 / 20000],
        B' := 63363 / 200,
        cert := { m := 633, r := 63 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (103 / 50) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 9), .pdd (93 / 20) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (99 / 20) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (54 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (201 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (109 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((5, 6), .pdd (37) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (407 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (441 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 666, r := 0, t := 1 }),
        ((6, 5), .pdd (313 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (349 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (767 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (833 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i2_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w7_1 chain_14_G_i2_r6 = true := by
  decide +kernel

def chain_14_G_i2_r7 : WIntervalChainRat := {
  r := 7,
  X := 14394744000 / 1831,
  Dcell := 1285245,
  W_lo := 15 / 4,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000],
    B' := 36643 / 100,
    cert := { m := 732, r := 43 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 6944600000000000000000000,
      nextRow := {
        Rs := [3 / 500, 47 / 2000, 37 / 1000, 99 / 2000, 63 / 1000, 311 / 4000],
        ds := [1439 / 10000000, 20647 / 10000000, 32533 / 10000000, 21689 / 5000000, 60743 / 10000000, 41517 / 5000000],
        B' := 15857 / 50,
        cert := { m := 634, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 666, r := 2 / 5, t := 2 }),
        ((2, 10), .pdd (11 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (63 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (87 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (421 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (493 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (6) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (757 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (457 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((5, 6), .pdd (903 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (121 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (153 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 666, r := 0, t := 1 }),
        ((6, 5), .pdd (23 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (17) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (229 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (289 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i2_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w7_1 chain_14_G_i2_r7 = true := by
  decide +kernel

def chain_14_G_i2_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 15 / 4,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000],
    B' := 70533 / 200,
    cert := { m := 705, r := 33 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 617180000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 99 / 4000, 37 / 1000, 99 / 2000, 63 / 1000],
        ds := [33 / 62500, 1921 / 1000000, 121 / 40000, 1081 / 250000, 3037 / 500000],
        B' := 60289 / 200,
        cert := { m := 602, r := 89 / 100, t := 6 }
      },
      closures := [
        ((1, 12), .pdd (9 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 9), .pdd (69 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (379 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (36 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (401 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (69 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (78 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((5, 6), .pdd (119 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (139 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (158 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 666, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i2_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w7_1 chain_14_G_i2_r8 = true := by
  decide +kernel

def chain_14_G_i2_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 15 / 4,
  W_hi := 7,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000],
    B' := 14083 / 40,
    cert := { m := 704, r := 3 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 414600000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 99 / 4000, 37 / 1000, 99 / 2000],
        ds := [33 / 62500, 1921 / 1000000, 121 / 40000, 1081 / 250000],
        B' := 61663 / 200,
        cert := { m := 616, r := 63 / 100, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (193 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 9), .pdd (19 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (413 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 8), .pdd (801 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (441 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 666, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 7), .pdd (31 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (87 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 666, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 666, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i2_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w7_1 chain_14_G_i2_r9 = true := by
  decide +kernel

private def Wlo_14_G (iv : Fin 3) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | 1 => 17 / 8
  | _ => 15 / 4

private def Whi_14_G (iv : Fin 3) : ℚ :=
  match iv.1 with
  | 0 => 17 / 8
  | 1 => 15 / 4
  | _ => 7

private def capsOf_14_G (iv : Fin 3) : List ℚ :=
  match iv.1 with
  | 0 => caps_14_w17_8
  | 1 => caps_14_w15_4
  | _ => caps_14_w7_1

private def chainOf_14_G (iv : Fin 3) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | 0, 0 => chain_14_G_i0_r4
  | 0, 1 => chain_14_G_i0_r5
  | 0, 2 => chain_14_G_i0_r6
  | 0, 3 => chain_14_G_i0_r7
  | 0, 4 => chain_14_G_i0_r8
  | 0, _ => chain_14_G_i0_r9
  | 1, 0 => chain_14_G_i1_r4
  | 1, 1 => chain_14_G_i1_r5
  | 1, 2 => chain_14_G_i1_r6
  | 1, 3 => chain_14_G_i1_r7
  | 1, 4 => chain_14_G_i1_r8
  | 1, _ => chain_14_G_i1_r9
  | _, 0 => chain_14_G_i2_r4
  | _, 1 => chain_14_G_i2_r5
  | _, 2 => chain_14_G_i2_r6
  | _, 3 => chain_14_G_i2_r7
  | _, 4 => chain_14_G_i2_r8
  | _, _ => chain_14_G_i2_r9

private def ivList_14_G : List (Fin 3) := List.finRange 3

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` Endpoint for `n = 14` (`k = 15`):**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14` (Stage 1 `FastGenum` plugs in as a one-liner),
ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_fourteen_multirank_W_G_of_primeDivs
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14)
    (hprime_divs : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fourteen_W_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 14 ((1 : ℝ) / (14 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_fourteen_W_G primes_fourteen_W_G
    334 16 5 100 modulus_fourteen_W_G primes_fourteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_G.toFinset, q) = NQ_fourteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_G_eq.symm)
  have hlog_ge : (B_tgt_fourteen_W_G : ℝ) ≤ Real.log ((360360 * NQ_fourteen_W_G : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v →
      360360 * NQ_fourteen_W_G ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 14) (M := 128)
    (by omega) hprev
    (D := 360360) (N_Q := NQ_fourteen_W_G) (Q := primes_fourteen_W_G.toFinset) (facs := facsBase14)
    (tab := GcdShiftGen.dmaxTable 14) (Mn := StagedCellsLow.sharpM_14)
    (B_tgt := B_tgt_fourteen_W_G) (B_prior := (some B_mid3_fourteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_14_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_fourteen_W_G_m3 hprev hgenum hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_14_ok sharpM_14_bound_staged
    ivList_14_G Wlo_14_G Whi_14_G capsOf_14_G (fun _ => Fin 6) chainOf_14_G
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (17 / 8 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_14_G], by norm_num [Wlo_14_G]; linarith, by norm_num [Whi_14_G]; linarith⟩
    · push Not at h0
      by_cases h1 : w ≤ (15 / 4 : ℝ)
      · exact ⟨⟨1, by omega⟩, by simp [ivList_14_G], by norm_num [Wlo_14_G]; linarith, by norm_num [Whi_14_G]; linarith⟩
      · push Not at h1
        exact ⟨⟨2, by omega⟩, by simp [ivList_14_G], by norm_num [Wlo_14_G]; linarith, by norm_num [Whi_14_G]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk <;> interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
    have hpart := exists_dual_basis_genum_14 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_14_zero_3 a hra ha_le; omega
      · have hrow : effCapG_14 4 a ≤ 585 := effCapG_14_rowCap_4 a hra ha_le
        have hr_eq : (chainOf_14_G iv ⟨0, by omega⟩).r = 4 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_14_G iv ⟨0, by omega⟩).Dcell = 585 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 4),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 4) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 4) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_14 5 a ≤ 7605 := effCapG_14_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_14_G iv ⟨1, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_14_G iv ⟨1, by omega⟩).Dcell = 7605 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_14 6 a ≤ 98865 := effCapG_14_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_14_G iv ⟨2, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_14_G iv ⟨2, by omega⟩).Dcell = 98865 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_14 7 a ≤ 1285245 := effCapG_14_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_14_G iv ⟨3, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_14_G iv ⟨3, by omega⟩).Dcell = 1285245 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_14 8 a ≤ 33046166 := effCapG_14_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_14_G iv ⟨4, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_14_G iv ⟨4, by omega⟩).Dcell = 33046166 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_14 9 a ≤ 10604499373 := effCapG_14_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_14_G iv ⟨5, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_14_G iv ⟨5, by omega⟩).Dcell = 10604499373 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_14_G iv ⟨5, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      have hDc_eq : (chainOf_14_G iv ⟨5, by omega⟩).Dcell = 10604499373 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 14) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 14) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_14_G ⟨0, hiv⟩ ⟨0, hck⟩ = chain_14_G_i0_r4 from rfl]; dsimp only [chain_14_G_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2609 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨0, hiv⟩ ⟨1, hck⟩ = chain_14_G_i0_r5 from rfl]; dsimp only [chain_14_G_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (1973 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨0, hiv⟩ ⟨2, hck⟩ = chain_14_G_i0_r6 from rfl]; dsimp only [chain_14_G_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨0, hiv⟩ ⟨3, hck⟩ = chain_14_G_i0_r7 from rfl]; dsimp only [chain_14_G_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨0, hiv⟩ ⟨4, hck⟩ = chain_14_G_i0_r8 from rfl]; dsimp only [chain_14_G_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨0, hiv⟩ ⟨5, hck⟩ = chain_14_G_i0_r9 from rfl]; dsimp only [chain_14_G_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_14_G ⟨1, hiv⟩ ⟨0, hck⟩ = chain_14_G_i1_r4 from rfl]; dsimp only [chain_14_G_i1_r4]
        exact MultiRankShapeCert.schurW (by omega) (34447 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r4_w17_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨1, hiv⟩ ⟨1, hck⟩ = chain_14_G_i1_r5 from rfl]; dsimp only [chain_14_G_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (4173 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r5_w17_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨1, hiv⟩ ⟨2, hck⟩ = chain_14_G_i1_r6 from rfl]; dsimp only [chain_14_G_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨1, hiv⟩ ⟨3, hck⟩ = chain_14_G_i1_r7 from rfl]; dsimp only [chain_14_G_i1_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨1, hiv⟩ ⟨4, hck⟩ = chain_14_G_i1_r8 from rfl]; dsimp only [chain_14_G_i1_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨1, hiv⟩ ⟨5, hck⟩ = chain_14_G_i1_r9 from rfl]; dsimp only [chain_14_G_i1_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_14_G ⟨2, hiv⟩ ⟨0, hck⟩ = chain_14_G_i2_r4 from rfl]; dsimp only [chain_14_G_i2_r4]
        exact MultiRankShapeCert.directW (by omega) (5121 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r4_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨2, hiv⟩ ⟨1, hck⟩ = chain_14_G_i2_r5 from rfl]; dsimp only [chain_14_G_i2_r5]
        exact MultiRankShapeCert.directW (by omega) (5123 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r5_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨2, hiv⟩ ⟨2, hck⟩ = chain_14_G_i2_r6 from rfl]; dsimp only [chain_14_G_i2_r6]
        exact MultiRankShapeCert.directW (by omega) (6406 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r6_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨2, hiv⟩ ⟨3, hck⟩ = chain_14_G_i2_r7 from rfl]; dsimp only [chain_14_G_i2_r7]
        exact MultiRankShapeCert.directW (by omega) (12817 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r7_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨2, hiv⟩ ⟨4, hck⟩ = chain_14_G_i2_r8 from rfl]; dsimp only [chain_14_G_i2_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨2, hiv⟩ ⟨5, hck⟩ = chain_14_G_i2_r9 from rfl]; dsimp only [chain_14_G_i2_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_14_w17_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_G, caps_14_w17_8] using hRle) (by simpa [capsOf_14_G, caps_14_w17_8] using hcap_ne) s hs
      simpa [Whi_14_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_14_w15_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_G, caps_14_w15_4] using hRle) (by simpa [capsOf_14_G, caps_14_w15_4] using hcap_ne) s hs
      simpa [Whi_14_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_14_w7_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_G, caps_14_w7_1] using hRle) (by simpa [capsOf_14_G, caps_14_w7_1] using hcap_ne) s hs
      simpa [Whi_14_G] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_14_G_i0_r4_ok
      · exact chain_14_G_i0_r5_ok
      · exact chain_14_G_i0_r6_ok
      · exact chain_14_G_i0_r7_ok
      · exact chain_14_G_i0_r8_ok
      · exact chain_14_G_i0_r9_ok
    · interval_cases ck
      · exact chain_14_G_i1_r4_ok
      · exact chain_14_G_i1_r5_ok
      · exact chain_14_G_i1_r6_ok
      · exact chain_14_G_i1_r7_ok
      · exact chain_14_G_i1_r8_ok
      · exact chain_14_G_i1_r9_ok
    · interval_cases ck
      · exact chain_14_G_i2_r4_ok
      · exact chain_14_G_i2_r5_ok
      · exact chain_14_G_i2_r6_ok
      · exact chain_14_G_i2_r7_ok
      · exact chain_14_G_i2_r8_ok
      · exact chain_14_G_i2_r9_ok

end LonelyRunner.FifteenWCerts
