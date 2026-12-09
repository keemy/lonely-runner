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
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 2048,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 396.0000`
- **Track `P` (pure-kernel, zero `GenumCaps`):** `56` primes `[191..547]`, `ln(D · ∏ Q) = 339.5255 > B_tgt = 331.0000` across `10` `W`-intervals.
- **Track `G` (parameterized on `GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14`):** `55` primes `[191..541]`, `ln(D · ∏ Q) = 333.2211 > B_tgt = 329.5000` across `9` `W`-intervals.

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
  [(1, 80), (1, 40), (149, 4000), (199, 4000), (253, 4000), (39, 500), (377, 4000), (113, 1000), (27, 200), (323, 2000), (391, 2000), (97, 400), (0, 1)]
def caps_14_w7_1 : List ℚ := ratCapsToList caps_14_w7_1_pairs
theorem caps_14_w7_1_ok : checkRatCapsNatDyadic 14 2048 7 1 caps_14_w7_1_pairs = true := by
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
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 14) (M := 2048)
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
      have h := LonelyRunner.rieszDelta_fourteen_ge; push_cast at h; linarith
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
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w7_1_ok j hj1 hjle R hR0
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

/-! ## §3  Track `P` (Pure-Kernel, Zero `GenumCaps`, `56` primes, `B_tgt = 331.0000`) -/

def B_tgt_fourteen_W_P : ℚ := 331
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
      331 0 0 1 modulus_fourteen_W_P = true := by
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
        Rs := [13 / 2000, 17 / 1000, 31 / 1000, 199 / 4000, 253 / 4000, 153 / 2000, 377 / 4000, 193 / 2000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1689 / 10000000, 9869 / 10000000, 12969 / 5000000, 4323 / 1250000, 46113 / 10000000, 12297 / 2000000, 4099 / 500000, 109307 / 10000000, 145743 / 10000000, 48581 / 2500000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 18809 / 50,
        cert := { m := 752, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 718, r := 0, t := 1 }),
        ((4, 7), .pdd (2700) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((4, 8), .pdd (1360) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((4, 9), .pdd (814) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((4, 10), .dmax { m := 718, r := 0, t := 1 }),
        ((5, 6), .pdd (14400) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((5, 7), .pdd (5460) { m := 767, r := 0, t := 1 } 384 0 0 1),
        ((5, 8), .pdd (2750) { m := 767, r := 0, t := 1 } 384 0 0 1),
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
        Rs := [7 / 1000, 9 / 500, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [1959 / 10000000, 5499 / 5000000, 12943 / 5000000, 6903 / 2000000, 46021 / 10000000, 30681 / 5000000, 10227 / 1250000, 3409 / 312500, 145451 / 10000000, 38787 / 2000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 749 / 2,
        cert := { m := 749, r := 0, t := 1 }
      },
      closures := [
        ((1, 13), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 10), .pdd (157 / 2) { m := 752, r := 0, t := 1 } 377 4 2 10),
        ((2, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 718, r := 0, t := 1 }),
        ((3, 8), .pdd (306) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((3, 9), .pdd (201) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((3, 10), .dmax { m := 718, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((6, 5), .pdd (33600) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((6, 6), .pdd (9990) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((6, 7), .pdd (4480) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((6, 8), .pdd (2540) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((8, 4), .pdd (739000) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((8, 5), .pdd (96000) { m := 752, r := 0, t := 1 } 377 0 0 1),
        ((8, 6), .pdd (28500) { m := 752, r := 0, t := 1 } 377 0 0 1)
      ]
    },
    {
      lamPrev := 164870000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 1 / 50, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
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
        Rs := [7 / 1000, 43 / 2000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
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
        Rs := [7 / 1000, 23 / 1000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 11 / 80, 11 / 60, 4 / 15, 13 / 30],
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
        Rs := [19 / 2000, 47 / 2000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 323 / 2000, 377 / 2000, 4 / 15, 13 / 30],
        ds := [3609 / 10000000, 9239 / 5000000, 16479 / 5000000, 8789 / 2000000, 59297 / 10000000, 79063 / 10000000, 52709 / 5000000, 70279 / 5000000, 187411 / 10000000, 321601 / 10000000, 214401 / 5000000, 355753 / 2500000, 23331 / 50000],
        B' := 35389 / 100,
        cert := { m := 707, r := 39 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 718, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 10), .pdd (367 / 10) { m := 736, r := 0, t := 1 } 369 0 0 1),
        ((2, 11), .dmax { m := 718, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 718, r := 0, t := 1 }),
        ((10, 3), .pdd (6700000) { m := 736, r := 0, t := 1 } 369 1 7 10),
        ((10, 4), .pdd (257000) { m := 736, r := 0, t := 1 } 369 0 0 1),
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
    331 0 0 1 modulus_fourteen_W_P primes_fourteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_P.toFinset, q) = NQ_fourteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_P_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 14) (M := 2048)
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
      simpa [chain_14_P_m0_r0, caps_14_w7_1] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w7_1_ok j hj1 hjle R hR0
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
        Rs := [1 / 210, 13 / 1000, 31 / 1000, 6 / 125, 253 / 4000, 149 / 2000, 377 / 4000, 101 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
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
        ((5, 6), .pdd (887 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((5, 7), .pdd (753 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((5, 8), .pdd (679 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((5, 9), .pdd (317 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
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
        Rs := [1 / 210, 17 / 1000, 17 / 500, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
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
        ((4, 7), .pdd (529 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((4, 8), .pdd (228 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((4, 9), .pdd (206 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((4, 10), .dmax { m := 704, r := 0, t := 1 }),
        ((6, 5), .pdd (363) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 6), .pdd (252) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 7), .pdd (202) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((6, 8), .pdd (174) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((8, 4), .pdd (2040) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((8, 5), .pdd (1040) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((8, 6), .pdd (720) { m := 718, r := 0, t := 1 } 359 0 0 1)
      ]
    },
    {
      lamPrev := 362250000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 17 / 1000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [999 / 10000000, 5279 / 5000000, 12969 / 5000000, 4323 / 1250000, 46113 / 10000000, 12297 / 2000000, 4099 / 500000, 109307 / 10000000, 145743 / 10000000, 48581 / 2500000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 37939 / 100,
        cert := { m := 758, r := 39 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 704, r := 0, t := 1 }),
        ((3, 8), .pdd (124 / 5) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((3, 9), .pdd (22) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((3, 10), .pdd (201 / 10) { m := 718, r := 0, t := 1 } 359 0 0 1),
        ((3, 11), .dmax { m := 704, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 331420000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 17 / 1000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 269 / 2000, 11 / 60, 4 / 15, 13 / 30],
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
        Rs := [11 / 2000, 9 / 500, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 69 / 500, 11 / 60, 4 / 15, 13 / 30],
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
        Rs := [7 / 1000, 9 / 400, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 321 / 2000, 377 / 2000, 4 / 15, 13 / 30],
        ds := [1959 / 10000000, 1143 / 625000, 33401 / 10000000, 8907 / 2000000, 59381 / 10000000, 3167 / 400000, 105567 / 10000000, 35189 / 2500000, 7507 / 400000, 321601 / 10000000, 214401 / 5000000, 355753 / 2500000, 23331 / 50000],
        B' := 35801 / 100,
        cert := { m := 716, r := 1 / 50, t := 2 }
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
      lamPrev := 15630000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200, 323 / 2000, 377 / 2000, 4 / 15, 13 / 30],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000, 7771 / 500000, 21821 / 1000000, 14833 / 500000, 7911 / 200000, 142301 / 1000000, 23331 / 50000],
        B' := 34977 / 100,
        cert := { m := 699, r := 27 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 704, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 704, r := 0, t := 1 }),
        ((2, 9), .pdd (197 / 10) { m := 716, r := 0, t := 1 } 359 0 0 1),
        ((2, 10), .pdd (84 / 5) { m := 716, r := 0, t := 1 } 359 0 0 1),
        ((2, 11), .dmax { m := 704, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 704, r := 0, t := 1 }),
        ((9, 3), .pdd (183000) { m := 716, r := 0, t := 1 } 359 0 0 1),
        ((9, 4), .pdd (21300) { m := 716, r := 0, t := 1 } 359 0 0 1),
        ((9, 5), .pdd (7390) { m := 716, r := 0, t := 1 } 359 0 0 1),
        ((10, 3), .pdd (242000) { m := 716, r := 0, t := 1 } 359 0 0 1),
        ((10, 4), .pdd (28100) { m := 716, r := 0, t := 1 } 359 0 0 1)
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
    331 0 0 1 modulus_fourteen_W_P primes_fourteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_P.toFinset, q) = NQ_fourteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_P_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 14) (M := 2048)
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
      simpa [chain_14_P_m1_r0, caps_14_w7_1] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w7_1_ok j hj1 hjle R hR0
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
        Rs := [1 / 210, 31 / 2000, 31 / 1000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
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
        ((4, 7), .pdd (29 / 2) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((4, 8), .pdd (149 / 10) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((4, 9), .pdd (77 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((4, 10), .dmax { m := 696, r := 0, t := 1 }),
        ((5, 6), .pdd (144 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((5, 7), .pdd (293 / 10) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((5, 8), .pdd (151 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((5, 9), .pdd (311 / 10) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((6, 5), .pdd (551 / 10) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((6, 6), .pdd (272 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((6, 7), .pdd (277 / 5) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((6, 8), .pdd (57) { m := 704, r := 0, t := 1 } 352 0 0 1),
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
        Rs := [1 / 210, 17 / 1000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 283 / 2000, 11 / 60, 4 / 15, 13 / 30],
        ds := [453 / 5000000, 10651 / 10000000, 29267 / 10000000, 39023 / 10000000, 52031 / 10000000, 111 / 16000, 92501 / 10000000, 24667 / 2000000, 164447 / 10000000, 219263 / 10000000, 1087 / 20000, 29997 / 200000, 23331 / 50000],
        B' := 9358 / 25,
        cert := { m := 748, r := 16 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (517 / 100) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((2, 12), .dmax { m := 696, r := 0, t := 1 }),
        ((3, 8), .pdd (451 / 50) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((3, 9), .pdd (903 / 100) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((3, 10), .pdd (909 / 100) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((3, 11), .dmax { m := 696, r := 0, t := 1 }),
        ((10, 3), .pdd (1790) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((10, 4), .pdd (937) { m := 704, r := 0, t := 1 } 352 0 0 1)
      ]
    },
    {
      lamPrev := 160660000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 23 / 1000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200, 323 / 2000, 377 / 2000, 4 / 15, 13 / 30],
        ds := [1209 / 10000000, 4987 / 2500000, 33357 / 10000000, 11119 / 2500000, 61013 / 10000000, 83329 / 10000000, 111951 / 10000000, 155421 / 10000000, 109109 / 5000000, 59333 / 2000000, 197777 / 5000000, 355753 / 2500000, 23331 / 50000],
        B' := 17961 / 50,
        cert := { m := 718, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 696, r := 0, t := 1 }),
        ((2, 10), .pdd (529 / 100) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((2, 11), .pdd (261 / 50) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((2, 12), .dmax { m := 696, r := 0, t := 1 }),
        ((9, 3), .pdd (1920) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((9, 4), .pdd (820) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((9, 5), .pdd (584) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((10, 3), .pdd (2540) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((10, 4), .pdd (1080) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((11, 3), .pdd (3310) { m := 704, r := 0, t := 1 } 352 0 0 1)
      ]
    },
    {
      lamPrev := 18582000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200, 323 / 2000, 377 / 2000, 4 / 15, 13 / 30],
        ds := [2559 / 10000000, 22437 / 10000000, 30499 / 10000000, 8699 / 2000000, 61013 / 10000000, 83329 / 10000000, 111951 / 10000000, 155421 / 10000000, 109109 / 5000000, 59333 / 2000000, 197777 / 5000000, 355753 / 2500000, 23331 / 50000],
        B' := 35393 / 100,
        cert := { m := 707, r := 43 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 696, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 696, r := 0, t := 1 }),
        ((2, 9), .pdd (229 / 25) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((2, 10), .pdd (423 / 50) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((2, 11), .dmax { m := 696, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 696, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 8728700000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200, 323 / 2000, 391 / 2000, 4 / 15, 13 / 30],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000, 7771 / 500000, 21821 / 1000000, 1257 / 40000, 48547 / 1000000, 2631 / 20000, 23331 / 50000],
        B' := 34849 / 100,
        cert := { m := 696, r := 49 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 696, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 696, r := 0, t := 1 }),
        ((11, 2), .pdd (1860000) { m := 704, r := 0, t := 1 } 352 0 0 1),
        ((11, 3), .pdd (31000) { m := 704, r := 0, t := 1 } 352 0 0 1)
      ]
    },
    {
      lamPrev := 4011500000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200, 323 / 2000, 391 / 2000, 4 / 15, 13 / 30],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000, 7771 / 500000, 21821 / 1000000, 1257 / 40000, 48547 / 1000000, 2631 / 20000, 23331 / 50000],
        B' := 34767 / 100,
        cert := { m := 695, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (63 / 20) { m := 696, r := 49 / 50, t := 4 } 349 8 63 1000),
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
    331 0 0 1 modulus_fourteen_W_P primes_fourteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_P.toFinset, q) = NQ_fourteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_P_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 14) (M := 2048)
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
      simpa [chain_14_P_m2_r0, caps_14_w7_1] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w7_1_ok j hj1 hjle R hR0
        (by simpa [caps_14_w7_1] using hRle) (by simpa [caps_14_w7_1] using hcap_ne) s hs)
    chain_14_P_m2_r0_ok

def B_mid3_fourteen_W_P : ℚ := 341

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
        ((2, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((3, 9), .pdd (79 / 20) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (9 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 682, r := 0, t := 1 }),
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
        Rs := [1 / 210, 33 / 2000, 31 / 1000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15],
        ds := [453 / 5000000, 9981 / 10000000, 12981 / 5000000, 34617 / 10000000, 46157 / 10000000, 61543 / 10000000, 41029 / 5000000, 109411 / 10000000, 72941 / 5000000, 19451 / 1000000],
        B' := 18817 / 50,
        cert := { m := 752, r := 17 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (76 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((3, 9), .pdd (519 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (113 / 20) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 682, r := 0, t := 1 }),
        ((4, 7), .pdd (747 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (421 / 50) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .pdd (93 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 10), .pdd (101 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 6), .pdd (131 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (151 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (17) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .pdd (94 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 5), .pdd (104 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 6), .pdd (247 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 7), .pdd (57 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 8), .pdd (321 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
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
        Rs := [1 / 210, 17 / 1000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 153 / 1000],
        ds := [453 / 5000000, 10651 / 10000000, 33847 / 10000000, 4513 / 1000000, 30087 / 5000000, 10029 / 1250000, 106977 / 10000000, 35659 / 2500000, 95091 / 5000000, 265523 / 10000000],
        B' := 9018 / 25,
        cert := { m := 721, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (373 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((3, 8), .pdd (132 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 9), .pdd (141 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (597 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 682, r := 0, t := 1 }),
        ((10, 3), .pdd (240) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((10, 4), .pdd (216) { m := 696, r := 0, t := 1 } 348 0 0 1)
      ]
    },
    {
      lamPrev := 8206600000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200, 323 / 2000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 8699 / 2000000, 61013 / 10000000, 83329 / 10000000, 111951 / 10000000, 155421 / 10000000, 109109 / 5000000, 157129 / 5000000],
        B' := 34749 / 100,
        cert := { m := 694, r := 49 / 50, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 682, r := 0, t := 1 }),
        ((2, 9), .pdd (223 / 50) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 10), .pdd (111 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 11), .pdd (117 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((9, 3), .pdd (931) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 4), .pdd (531) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 5), .pdd (431) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((10, 3), .pdd (1230) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((10, 4), .pdd (702) { m := 696, r := 0, t := 1 } 348 0 0 1)
      ]
    },
    {
      lamPrev := 1240400000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200, 323 / 2000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000, 7771 / 500000, 21821 / 1000000, 1257 / 40000],
        B' := 8541 / 25,
        cert := { m := 683, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (57 / 20) { m := 694, r := 0, t := 1 } 348 0 0 1),
        ((1, 13), .dmax { m := 682, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 537950000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200, 323 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000, 7771 / 500000, 21821 / 1000000, 1257 / 40000],
        B' := 17041 / 50,
        cert := { m := 681, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (183 / 100) { m := 683, r := 0, t := 1 } 342 0 0 1),
        ((1, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 682, r := 0, t := 1 })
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
        ((2, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((3, 9), .pdd (203 / 50) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (121 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 682, r := 0, t := 1 }),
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
        Rs := [7 / 1000, 47 / 2000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200],
        ds := [1959 / 10000000, 20127 / 10000000, 16479 / 5000000, 8789 / 2000000, 61013 / 10000000, 83329 / 10000000, 111951 / 10000000, 155421 / 10000000, 109109 / 5000000],
        B' := 17173 / 50,
        cert := { m := 686, r := 23 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 682, r := 0, t := 1 }),
        ((2, 10), .pdd (427 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 11), .pdd (23 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((3, 8), .pdd (837 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 9), .pdd (877 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (19 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 682, r := 0, t := 1 }),
        ((4, 7), .pdd (18) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (91 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .pdd (191 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 10), .dmax { m := 682, r := 0, t := 1 }),
        ((5, 6), .pdd (183 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (182 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (184 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .dmax { m := 682, r := 0, t := 1 }),
        ((6, 5), .pdd (357 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 6), .pdd (69) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 7), .pdd (344 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 8), .pdd (347 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 4), .pdd (230) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 5), .pdd (204) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((8, 6), .pdd (197) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 3), .pdd (512) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 4), .pdd (339) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((9, 5), .pdd (301) { m := 696, r := 0, t := 1 } 348 0 0 1)
      ]
    },
    {
      lamPrev := 530680000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000, 7771 / 500000, 21821 / 1000000],
        B' := 16823 / 50,
        cert := { m := 672, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (217 / 100) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((1, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 682, r := 0, t := 1 }),
        ((2, 9), .pdd (491 / 100) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((2, 10), .pdd (26 / 5) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((2, 11), .dmax { m := 682, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 682, r := 0, t := 1 })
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
        ((2, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((3, 9), .pdd (401 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (489 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 682, r := 0, t := 1 }),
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
        Rs := [7 / 1000, 47 / 2000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000],
        ds := [1959 / 10000000, 20127 / 10000000, 16479 / 5000000, 8789 / 2000000, 61013 / 10000000, 83329 / 10000000, 111951 / 10000000, 155421 / 10000000],
        B' := 33659 / 100,
        cert := { m := 673, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 682, r := 0, t := 1 }),
        ((2, 10), .pdd (411 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 11), .pdd (443 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((3, 8), .pdd (763 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 9), .pdd (42 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (457 / 50) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 682, r := 0, t := 1 }),
        ((4, 7), .pdd (149 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (83 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .pdd (91 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 10), .dmax { m := 682, r := 0, t := 1 }),
        ((5, 6), .pdd (57 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (301 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (67 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .dmax { m := 682, r := 0, t := 1 }),
        ((6, 5), .pdd (529 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 6), .pdd (537 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 7), .pdd (284 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 8), .pdd (633 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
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
        Rs := [1 / 210, 17 / 1000, 31 / 1000, 199 / 4000, 253 / 4000, 77 / 1000, 377 / 4000],
        ds := [453 / 5000000, 10651 / 10000000, 26877 / 10000000, 12083 / 2500000, 64443 / 10000000, 21481 / 2500000, 2363 / 200000],
        B' := 8426 / 25,
        cert := { m := 674, r := 2 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (69 / 20) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((3, 9), .pdd (142 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (131 / 20) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 682, r := 0, t := 1 }),
        ((4, 7), .pdd (703 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (861 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .pdd (51 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 10), .dmax { m := 682, r := 0, t := 1 }),
        ((5, 6), .pdd (111 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (71 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (87 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .pdd (103 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 8699 / 2000000, 61013 / 10000000, 83329 / 10000000],
        B' := 6313 / 20,
        cert := { m := 631, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 682, r := 0, t := 1 }),
        ((2, 9), .pdd (101 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 10), .pdd (87 / 20) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 11), .pdd (93 / 20) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((3, 8), .pdd (173 / 20) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 9), .pdd (469 / 50) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .pdd (101 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 11), .dmax { m := 682, r := 0, t := 1 }),
        ((4, 7), .pdd (86 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (94 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .pdd (102 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 10), .dmax { m := 682, r := 0, t := 1 }),
        ((5, 6), .pdd (313 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (347 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (38) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .dmax { m := 682, r := 0, t := 1 }),
        ((6, 5), .pdd (531 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 6), .pdd (296 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 7), .pdd (131 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((6, 8), .pdd (359 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1)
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000],
        B' := 30033 / 100,
        cert := { m := 600, r := 33 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (311 / 100) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((1, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 682, r := 0, t := 1 }),
        ((2, 9), .pdd (77 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 10), .pdd (194 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 11), .dmax { m := 682, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((3, 8), .pdd (179 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 9), .pdd (179 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .dmax { m := 682, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 682, r := 0, t := 1 }),
        ((4, 7), .pdd (197 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (194 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .dmax { m := 682, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 682, r := 0, t := 1 }),
        ((5, 6), .pdd (165 / 2) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 7), .pdd (398 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 8), .pdd (393 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((5, 9), .dmax { m := 682, r := 0, t := 1 })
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000],
        B' := 30723 / 100,
        cert := { m := 614, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (84 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((1, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 682, r := 0, t := 1 }),
        ((2, 9), .pdd (423 / 50) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 10), .pdd (211 / 25) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((2, 11), .dmax { m := 682, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 682, r := 0, t := 1 }),
        ((3, 8), .pdd (199 / 10) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 9), .pdd (98 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((3, 10), .dmax { m := 682, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 682, r := 0, t := 1 }),
        ((4, 7), .pdd (222 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 8), .pdd (216 / 5) { m := 696, r := 0, t := 1 } 348 0 0 1),
        ((4, 9), .dmax { m := 682, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 682, r := 0, t := 1 })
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
    331 0 0 1 modulus_fourteen_W_P primes_fourteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_P.toFinset, q) = NQ_fourteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_P_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 14) (M := 2048)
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
      have h := LonelyRunner.rieszDelta_fourteen_ge; push_cast at h; linarith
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
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w7_1_ok j hj1 hjle R hR0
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

def caps_14_w11_8_pairs : List (ℕ × ℕ) :=
  [(1, 80), (1, 40), (3, 80), (207, 4000), (27, 400), (339, 4000), (13, 125), (503, 4000), (151, 1000), (181, 1000), (437, 2000), (537, 2000), (0, 1)]
def caps_14_w11_8 : List ℚ := ratCapsToList caps_14_w11_8_pairs
theorem caps_14_w11_8_ok : checkRatCapsNatDyadic 14 2048 11 8 caps_14_w11_8_pairs = true := by
  decide +kernel

def chain_14_P_i0_r3 : WIntervalChainRat := {
  r := 3,
  X := 352800 / 3427,
  Dcell := 45,
  W_lo := 1 / 2,
  W_hi := 11 / 8,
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
        Rs := [1 / 210, 2 / 195, 43 / 2000, 17 / 500, 103 / 2000, 8 / 125, 141 / 2000, 47 / 500, 1 / 10, 2 / 15],
        ds := [453 / 5000000, 33 / 100000, 357 / 250000, 27531 / 10000000, 9177 / 2500000, 3059 / 625000, 65259 / 10000000, 21753 / 2500000, 7251 / 625000, 7777 / 250000],
        B' := 78921 / 200,
        cert := { m := 789, r := 21 / 100, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (21 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (89 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (17 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (391 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (603 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (21 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (232 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (7) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 1039900000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 11 / 400, 41 / 1000, 113 / 2000, 141 / 2000, 47 / 500, 47 / 500, 129 / 1000, 2 / 15],
        ds := [453 / 5000000, 2191 / 5000000, 24957 / 10000000, 6703 / 2000000, 44687 / 10000000, 59583 / 10000000, 19861 / 2500000, 52963 / 5000000, 19159 / 1250000, 204363 / 10000000],
        B' := 19141 / 50,
        cert := { m := 765, r := 16 / 25, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (43 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (411 / 250) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (129 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (341 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (106 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (87 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (489 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (32 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (213 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (333 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (937 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (153 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (239 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (91 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 193090000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 13 / 400, 207 / 4000, 27 / 400, 339 / 4000, 19 / 200, 503 / 4000, 259 / 2000, 277 / 2000],
        ds := [453 / 5000000, 10651 / 10000000, 28021 / 10000000, 18681 / 5000000, 6227 / 1250000, 33211 / 5000000, 88563 / 10000000, 23617 / 2000000, 157447 / 10000000, 20993 / 1000000],
        B' := 74323 / 200,
        cert := { m := 743, r := 23 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (77 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (37 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (353 / 200) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (109 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (259 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (63 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (241 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (63 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (389 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (231 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (81 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (459 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (6) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (741 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (359 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (144 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (204 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (107 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (739 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (459 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (181 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (29 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (52 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (41 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (363 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (103 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 38945000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 11 / 500, 3 / 80, 207 / 4000, 27 / 400, 339 / 4000, 13 / 125, 503 / 4000, 151 / 1000, 181 / 1000],
        ds := [453 / 5000000, 18451 / 10000000, 18443 / 5000000, 50867 / 10000000, 75119 / 10000000, 105041 / 10000000, 72661 / 5000000, 99931 / 5000000, 279489 / 10000000, 9959 / 250000],
        B' := 6839 / 20,
        cert := { m := 683, r := 9 / 10, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (157 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (107 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (62 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (29 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (33 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((7, 4), .pdd (801 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (13) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (183 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (118 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (833 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (171 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (277 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (21 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (108 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 562290000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 3 / 80, 207 / 4000, 27 / 400, 339 / 4000, 13 / 125, 503 / 4000, 151 / 1000, 181 / 1000],
        ds := [39 / 62500, 937 / 500000, 781 / 250000, 2543 / 500000, 7511 / 1000000, 1313 / 125000, 3633 / 250000, 9993 / 500000, 6987 / 250000, 9959 / 250000],
        B' := 65899 / 200,
        cert := { m := 658, r := 99 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (399 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (101 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i0_r3_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w11_8 chain_14_P_i0_r3 = true := by
  decide +kernel

def chain_14_P_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 4586400 / 2609,
  Dcell := 585,
  W_lo := 1 / 2,
  W_hi := 11 / 8,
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
        Rs := [1 / 210, 2 / 195, 47 / 2000, 37 / 1000, 107 / 2000, 69 / 1000, 29 / 400, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 447 / 250000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000],
        B' := 77801 / 200,
        cert := { m := 778, r := 1 / 100, t := 2 }
      },
      closures := [
        ((3, 10), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (231 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (64 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (89 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (211 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (459 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (77 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (583 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (289 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (499 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (39 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (33 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 355550000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 29 / 2000, 31 / 1000, 91 / 2000, 129 / 2000, 149 / 2000, 47 / 500, 53 / 500, 259 / 2000],
        ds := [453 / 5000000, 3751 / 5000000, 15013 / 5000000, 42621 / 10000000, 14207 / 2500000, 75771 / 10000000, 101029 / 10000000, 67353 / 5000000, 221347 / 10000000],
        B' := 35941 / 100,
        cert := { m := 718, r := 41 / 50, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (149 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (143 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (39 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (67 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (71 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (116 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (337 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (231 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (613 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (479 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (181 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (993 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (22 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (773 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (117 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (468 / 125) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (423 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (263 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 5185200000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 1 / 40, 3 / 80, 207 / 4000, 27 / 400, 339 / 4000, 13 / 125, 503 / 4000, 151 / 1000],
        ds := [1959 / 10000000, 23037 / 10000000, 15623 / 5000000, 50867 / 10000000, 75119 / 10000000, 105041 / 10000000, 72661 / 5000000, 99931 / 5000000, 279489 / 10000000],
        B' := 16673 / 50,
        cert := { m := 666, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (197 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (453 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (527 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (179 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (204 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (469 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (58 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (137 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (78 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (33 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (41 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (243 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (277 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (101 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (136 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (339 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (40) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (309 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (208 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (259 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (287 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (216 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (291 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 127330000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 3 / 80, 207 / 4000, 27 / 400, 339 / 4000, 13 / 125, 503 / 4000, 151 / 1000],
        ds := [39 / 62500, 937 / 500000, 781 / 250000, 2543 / 500000, 7511 / 1000000, 1313 / 125000, 3633 / 250000, 9993 / 500000, 6987 / 250000],
        B' := 1634 / 5,
        cert := { m := 653, r := 3 / 5, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (113 / 100) { m := 666, r := 0, t := 1 } 334 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i0_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w11_8 chain_14_P_i0_r4 = true := by
  decide +kernel

def chain_14_P_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 1973,
  Dcell := 7605,
  W_lo := 1 / 2,
  W_hi := 11 / 8,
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
        Rs := [1 / 210, 23 / 2000, 53 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 89 / 1000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 22797 / 10000000, 16869 / 5000000, 8997 / 2000000, 59981 / 10000000, 3199 / 400000, 53317 / 5000000],
        B' := 73303 / 200,
        cert := { m := 733, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (83 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (283 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (233 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (221 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (309 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (481 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (137 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (323 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (269 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (419 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (883 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (643 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (25 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 10824000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 47 / 2000, 3 / 80, 207 / 4000, 27 / 400, 339 / 4000, 13 / 125, 503 / 4000],
        ds := [1689 / 10000000, 20397 / 10000000, 8539 / 2500000, 50867 / 10000000, 75119 / 10000000, 105041 / 10000000, 72661 / 5000000, 99931 / 5000000],
        B' := 65919 / 200,
        cert := { m := 659, r := 19 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (697 / 500) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (197 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (57 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (297 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (183 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (87 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (19 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (123 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (379 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (697 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (453 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (117 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (72 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (9) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (62 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (161 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (104 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (237 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (74 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (102 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (133 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (29 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (227 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (156 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i0_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w11_8 chain_14_P_i0_r5 = true := by
  decide +kernel

def chain_14_P_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 1 / 2,
  W_hi := 11 / 8,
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
        Rs := [1 / 210, 17 / 1000, 4 / 125, 207 / 4000, 27 / 400, 163 / 2000, 47 / 500],
        ds := [453 / 5000000, 10651 / 10000000, 29397 / 10000000, 9641 / 2000000, 32137 / 5000000, 85699 / 10000000, 57133 / 5000000],
        B' := 67341 / 200,
        cert := { m := 673, r := 41 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (52 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (237 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (11 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (313 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (104 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (21 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (66 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (419 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (597 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (198 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (68 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (509 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (807 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (23 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (53 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (248 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (157 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 114870000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 3 / 80, 207 / 4000, 27 / 400, 339 / 4000, 13 / 125],
        ds := [39 / 62500, 937 / 500000, 781 / 250000, 2543 / 500000, 7511 / 1000000, 1313 / 125000, 3633 / 250000],
        B' := 7856 / 25,
        cert := { m := 628, r := 12 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (31 / 20) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (161 / 50) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (357 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (327 / 50) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (371 / 50) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (247 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (323 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (393 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (459 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (61 / 2) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (407 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (266 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (649 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i0_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w11_8 chain_14_P_i0_r6 = true := by
  decide +kernel

def chain_14_P_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 1 / 2,
  W_hi := 11 / 8,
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
        Rs := [7 / 1000, 1 / 40, 3 / 80, 207 / 4000, 27 / 400, 339 / 4000],
        ds := [1959 / 10000000, 23037 / 10000000, 15623 / 5000000, 50867 / 10000000, 75119 / 10000000, 105041 / 10000000],
        B' := 3113 / 10,
        cert := { m := 622, r := 3 / 5, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (29 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (87 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (33 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (201 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (473 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (134 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (171 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (208 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (749 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (51 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (13) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (159 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (219 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (133 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (91 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (116 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i0_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w11_8 chain_14_P_i0_r7 = true := by
  decide +kernel

def chain_14_P_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 1 / 2,
  W_hi := 11 / 8,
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
        Rs := [1 / 80, 1 / 40, 3 / 80, 207 / 4000, 27 / 400],
        ds := [39 / 62500, 937 / 500000, 781 / 250000, 2543 / 500000, 7511 / 1000000],
        B' := 59521 / 200,
        cert := { m := 595, r := 21 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (367 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (341 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (383 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (123 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (141 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (159 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (197 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (117 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (27) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i0_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w11_8 chain_14_P_i0_r8 = true := by
  decide +kernel

def chain_14_P_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 1 / 2,
  W_hi := 11 / 8,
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
        Rs := [1 / 80, 1 / 40, 3 / 80, 207 / 4000],
        ds := [39 / 62500, 937 / 500000, 781 / 250000, 2543 / 500000],
        B' := 61191 / 200,
        cert := { m := 611, r := 91 / 100, t := 8 }
      },
      closures := [
        ((1, 11), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (73 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (399 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (759 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (421 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (139 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (157 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (87 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i0_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w11_8 chain_14_P_i0_r9 = true := by
  decide +kernel

def caps_14_w25_16_pairs : List (ℕ × ℕ) :=
  [(1, 80), (1, 40), (149, 4000), (41, 800), (267, 4000), (21, 250), (103, 1000), (249, 2000), (597, 4000), (179, 1000), (27, 125), (531, 2000), (0, 1)]
def caps_14_w25_16 : List ℚ := ratCapsToList caps_14_w25_16_pairs
theorem caps_14_w25_16_ok : checkRatCapsNatDyadic 14 2048 25 16 caps_14_w25_16_pairs = true := by
  decide +kernel

def chain_14_P_i1_r3 : WIntervalChainRat := {
  r := 3,
  X := 100800 / 1009,
  Dcell := 45,
  W_lo := 11 / 8,
  W_hi := 25 / 16,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000],
    B' := 81819 / 200,
    cert := { m := 818, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 8492800000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 43 / 2000, 17 / 500, 103 / 2000, 8 / 125, 141 / 2000, 47 / 500, 1 / 10, 2 / 15],
        ds := [453 / 5000000, 33 / 100000, 357 / 250000, 27531 / 10000000, 9177 / 2500000, 3059 / 625000, 65259 / 10000000, 21753 / 2500000, 7251 / 625000, 7777 / 250000],
        B' := 78879 / 200,
        cert := { m := 788, r := 79 / 100, t := 6 }
      },
      closures := [
        ((3, 10), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (21 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (89 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (17 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (391 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (603 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (21 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (232 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (7) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 1039900000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 11 / 400, 41 / 1000, 113 / 2000, 141 / 2000, 47 / 500, 47 / 500, 129 / 1000, 2 / 15],
        ds := [453 / 5000000, 2191 / 5000000, 24957 / 10000000, 6703 / 2000000, 44687 / 10000000, 59583 / 10000000, 19861 / 2500000, 52963 / 5000000, 19159 / 1250000, 204363 / 10000000],
        B' := 38261 / 100,
        cert := { m := 765, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (43 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (411 / 250) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (129 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (341 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (106 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (87 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (489 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (32 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (213 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (333 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (937 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (153 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (239 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (91 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 193090000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 13 / 400, 41 / 800, 267 / 4000, 21 / 250, 19 / 200, 249 / 2000, 259 / 2000, 277 / 2000],
        ds := [453 / 5000000, 10651 / 10000000, 28021 / 10000000, 18681 / 5000000, 6227 / 1250000, 33211 / 5000000, 88563 / 10000000, 23617 / 2000000, 157447 / 10000000, 20993 / 1000000],
        B' := 74281 / 200,
        cert := { m := 742, r := 81 / 100, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (77 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (37 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (353 / 200) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (109 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (259 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (63 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (61 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (319 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (197 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (117 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (117 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (153 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (189 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (183 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (587 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (831 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (109 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (739 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (118 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (931 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (52 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (41 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (363 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (103 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 38945000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 11 / 500, 149 / 4000, 41 / 800, 267 / 4000, 21 / 250, 103 / 1000, 249 / 2000, 597 / 4000, 179 / 1000],
        ds := [453 / 5000000, 18451 / 10000000, 18069 / 5000000, 9911 / 2000000, 1143 / 156250, 104007 / 10000000, 28421 / 2000000, 19563 / 1000000, 54197 / 2000000, 195289 / 5000000],
        B' := 17149 / 50,
        cert := { m := 685, r := 24 / 25, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (157 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (107 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (73 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((7, 4), .pdd (41 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (133 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (187 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (241 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (216 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (177 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (144 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (109 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (112 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 671470000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 41 / 800, 267 / 4000, 21 / 250, 103 / 1000, 249 / 2000, 597 / 4000, 179 / 1000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 991 / 200000, 1463 / 200000, 13 / 1250, 1421 / 100000, 19563 / 1000000, 13549 / 500000, 39057 / 1000000],
        B' := 66111 / 200,
        cert := { m := 661, r := 11 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (41 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (177 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (19 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (387 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i1_r3_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w25_16 chain_14_P_i1_r3 = true := by
  decide +kernel

def chain_14_P_i1_r4 : WIntervalChainRat := {
  r := 4,
  X := 4586400 / 2609,
  Dcell := 585,
  W_lo := 11 / 8,
  W_hi := 25 / 16,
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
        Rs := [1 / 210, 2 / 195, 47 / 2000, 37 / 1000, 107 / 2000, 69 / 1000, 29 / 400, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 447 / 250000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000],
        B' := 77801 / 200,
        cert := { m := 778, r := 1 / 100, t := 2 }
      },
      closures := [
        ((3, 10), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (231 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (64 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (89 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (211 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (459 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (77 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (583 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (289 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (499 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (39 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (33 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 355550000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 29 / 2000, 31 / 1000, 91 / 2000, 129 / 2000, 149 / 2000, 47 / 500, 53 / 500, 259 / 2000],
        ds := [453 / 5000000, 3751 / 5000000, 15013 / 5000000, 42621 / 10000000, 14207 / 2500000, 75771 / 10000000, 101029 / 10000000, 67353 / 5000000, 221347 / 10000000],
        B' := 35941 / 100,
        cert := { m := 718, r := 41 / 50, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (149 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (143 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (39 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (67 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (71 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (116 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (337 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (231 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (613 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (479 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (181 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (993 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (22 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (773 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (117 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (468 / 125) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (423 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (263 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 5185200000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 41 / 800, 267 / 4000, 21 / 250, 103 / 1000, 249 / 2000, 597 / 4000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 9911 / 2000000, 1143 / 156250, 104007 / 10000000, 28421 / 2000000, 19563 / 1000000, 54197 / 2000000],
        B' := 1673 / 5,
        cert := { m := 669, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (397 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (114 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (363 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (207 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (951 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (59 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (139 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (159 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (209 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (247 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (141 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (207 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (279 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (347 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (41) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (159 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (214 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (533 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (149 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (224 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (302 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 149790000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 41 / 800, 267 / 4000, 21 / 250, 103 / 1000, 249 / 2000, 597 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 991 / 200000, 1463 / 200000, 13 / 1250, 1421 / 100000, 19563 / 1000000, 13549 / 500000],
        B' := 32793 / 100,
        cert := { m := 655, r := 43 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (61 / 50) { m := 669, r := 0, t := 1 } 335 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i1_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w25_16 chain_14_P_i1_r4 = true := by
  decide +kernel

def chain_14_P_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 1973,
  Dcell := 7605,
  W_lo := 11 / 8,
  W_hi := 25 / 16,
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
        Rs := [1 / 210, 23 / 2000, 53 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 89 / 1000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 22797 / 10000000, 16869 / 5000000, 8997 / 2000000, 59981 / 10000000, 3199 / 400000, 53317 / 5000000],
        B' := 73303 / 200,
        cert := { m := 733, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (83 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (283 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (233 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (221 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (309 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (481 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (137 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (323 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (269 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (419 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (883 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (643 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (25 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 10824000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 47 / 2000, 149 / 4000, 41 / 800, 267 / 4000, 21 / 250, 103 / 1000, 249 / 2000],
        ds := [1689 / 10000000, 20397 / 10000000, 33409 / 10000000, 9911 / 2000000, 1143 / 156250, 104007 / 10000000, 28421 / 2000000, 19563 / 1000000],
        B' := 66099 / 200,
        cert := { m := 660, r := 99 / 100, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (697 / 500) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (197 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (57 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (92 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (219 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (241 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (156 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (192 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (711 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (231 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (12) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (147 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (917 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (63 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (82 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (106 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (97 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (76 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (209 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (136 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (233 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (321 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i1_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w25_16 chain_14_P_i1_r5 = true := by
  decide +kernel

def chain_14_P_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 11 / 8,
  W_hi := 25 / 16,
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
        Rs := [1 / 210, 17 / 1000, 4 / 125, 41 / 800, 267 / 4000, 163 / 2000, 47 / 500],
        ds := [453 / 5000000, 10651 / 10000000, 29397 / 10000000, 9641 / 2000000, 32137 / 5000000, 85699 / 10000000, 57133 / 5000000],
        B' := 67341 / 200,
        cert := { m := 673, r := 41 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (52 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (237 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (317 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (421 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (133 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (269 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (427 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (609 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (202 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (68 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (509 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (807 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (23 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (53 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (248 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (157 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 114870000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 41 / 800, 267 / 4000, 21 / 250, 103 / 1000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 991 / 200000, 1463 / 200000, 13 / 1250, 1421 / 100000],
        B' := 63001 / 200,
        cert := { m := 630, r := 1 / 100, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (31 / 20) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (161 / 50) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (357 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (659 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (747 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (251 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (329 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (401 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (234 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (313 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (417 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (109 / 2) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (133 / 2) { m := 673, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i1_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w25_16 chain_14_P_i1_r6 = true := by
  decide +kernel

def chain_14_P_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 11 / 8,
  W_hi := 25 / 16,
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 41 / 800, 267 / 4000, 21 / 250],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 9911 / 2000000, 1143 / 156250, 104007 / 10000000],
        B' := 62383 / 200,
        cert := { m := 623, r := 83 / 100, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (29 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (87 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (81 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (477 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (136 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (693 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (211 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (763 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (52 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (133 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (81 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (893 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (68 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (37 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (118 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i1_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w25_16 chain_14_P_i1_r7 = true := by
  decide +kernel

def chain_14_P_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 11 / 8,
  W_hi := 25 / 16,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 41 / 800, 267 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 991 / 200000, 1463 / 200000],
        B' := 14907 / 50,
        cert := { m := 596, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (367 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (687 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (193 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (25 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (143 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (161 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (201 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (239 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (55 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i1_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w25_16 chain_14_P_i1_r8 = true := by
  decide +kernel

def chain_14_P_i1_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 11 / 8,
  W_hi := 25 / 16,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 41 / 800],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 991 / 200000],
        B' := 30631 / 100,
        cert := { m := 612, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (73 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (399 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (153 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (212 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (141 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (159 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i1_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w25_16 chain_14_P_i1_r9 = true := by
  decide +kernel

def caps_14_w7_4_pairs : List (ℕ × ℕ) :=
  [(1, 80), (1, 40), (149, 4000), (51, 1000), (53, 800), (333, 4000), (51, 500), (493, 4000), (37, 250), (709, 4000), (107, 500), (1053, 4000), (0, 1)]
def caps_14_w7_4 : List ℚ := ratCapsToList caps_14_w7_4_pairs
theorem caps_14_w7_4_ok : checkRatCapsNatDyadic 14 2048 7 4 caps_14_w7_4_pairs = true := by
  decide +kernel

def chain_14_P_i2_r3 : WIntervalChainRat := {
  r := 3,
  X := 3528000 / 40477,
  Dcell := 45,
  W_lo := 25 / 16,
  W_hi := 7 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000],
    B' := 20407 / 50,
    cert := { m := 816, r := 7 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 8492800000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 43 / 2000, 17 / 500, 103 / 2000, 8 / 125, 141 / 2000, 47 / 500, 1 / 10, 2 / 15],
        ds := [453 / 5000000, 33 / 100000, 357 / 250000, 27531 / 10000000, 9177 / 2500000, 3059 / 625000, 65259 / 10000000, 21753 / 2500000, 7251 / 625000, 7777 / 250000],
        B' := 9836 / 25,
        cert := { m := 786, r := 22 / 25, t := 6 }
      },
      closures := [
        ((3, 10), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (21 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (89 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (17 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (391 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (603 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (21 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (232 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (7) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 1039900000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 11 / 400, 41 / 1000, 113 / 2000, 141 / 2000, 47 / 500, 47 / 500, 129 / 1000, 2 / 15],
        ds := [453 / 5000000, 2191 / 5000000, 24957 / 10000000, 6703 / 2000000, 44687 / 10000000, 59583 / 10000000, 19861 / 2500000, 52963 / 5000000, 19159 / 1250000, 204363 / 10000000],
        B' := 76331 / 200,
        cert := { m := 763, r := 31 / 100, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (43 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (411 / 250) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (129 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (341 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (106 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (87 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (489 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (32 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (213 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (333 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (937 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (153 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (239 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (91 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 193090000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 13 / 400, 51 / 1000, 53 / 800, 333 / 4000, 19 / 200, 493 / 4000, 259 / 2000, 277 / 2000],
        ds := [453 / 5000000, 10651 / 10000000, 28021 / 10000000, 18681 / 5000000, 6227 / 1250000, 33211 / 5000000, 88563 / 10000000, 23617 / 2000000, 157447 / 10000000, 20993 / 1000000],
        B' := 7409 / 20,
        cert := { m := 740, r := 9 / 10, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (77 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (37 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (353 / 200) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (109 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (259 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (63 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (123 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (321 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (397 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (118 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (67 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (237 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (31 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (383 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (373 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (299 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (847 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (111 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (739 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (97 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (957 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (77 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (52 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (41 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (363 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (103 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 38945000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 11 / 500, 149 / 4000, 51 / 1000, 53 / 800, 333 / 4000, 51 / 500, 493 / 4000, 37 / 250, 709 / 4000],
        ds := [453 / 5000000, 18451 / 10000000, 18069 / 5000000, 12133 / 2500000, 14303 / 2000000, 101649 / 10000000, 138923 / 10000000, 191443 / 10000000, 26851 / 1000000, 47563 / 1250000],
        B' := 6861 / 20,
        cert := { m := 686, r := 1 / 10, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (157 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (107 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (73 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((7, 4), .pdd (42 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (68 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (96 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (247 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (222 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (91 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (59 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (113 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (116 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 777040000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 51 / 1000, 53 / 800, 333 / 4000, 51 / 500, 493 / 4000, 37 / 250, 709 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4853 / 1000000, 7151 / 1000000, 2541 / 250000, 3473 / 250000, 2393 / 125000, 26851 / 1000000, 761 / 20000],
        B' := 16531 / 50,
        cert := { m := 661, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (159 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (43 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (73 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (373 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i2_r3_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_4 chain_14_P_i2_r3 = true := by
  decide +kernel

def chain_14_P_i2_r4 : WIntervalChainRat := {
  r := 4,
  X := 4586400 / 2609,
  Dcell := 585,
  W_lo := 25 / 16,
  W_hi := 7 / 4,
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
        Rs := [1 / 210, 2 / 195, 47 / 2000, 37 / 1000, 107 / 2000, 69 / 1000, 29 / 400, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 447 / 250000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000],
        B' := 77801 / 200,
        cert := { m := 778, r := 1 / 100, t := 2 }
      },
      closures := [
        ((3, 10), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (231 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (64 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (89 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (211 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (459 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (77 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (583 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (289 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (499 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (39 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (33 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 355550000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 29 / 2000, 31 / 1000, 91 / 2000, 129 / 2000, 149 / 2000, 47 / 500, 53 / 500, 259 / 2000],
        ds := [453 / 5000000, 3751 / 5000000, 15013 / 5000000, 42621 / 10000000, 14207 / 2500000, 75771 / 10000000, 101029 / 10000000, 67353 / 5000000, 221347 / 10000000],
        B' := 35941 / 100,
        cert := { m := 718, r := 41 / 50, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (149 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (143 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (39 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (67 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (71 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (116 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (337 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (231 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (613 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (479 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (181 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (993 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (22 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (773 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (117 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (468 / 125) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (423 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (263 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 5185200000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 51 / 1000, 53 / 800, 333 / 4000, 51 / 500, 493 / 4000, 37 / 250],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 12133 / 2500000, 14303 / 2000000, 101649 / 10000000, 138923 / 10000000, 191443 / 10000000, 26851 / 1000000],
        B' := 67087 / 200,
        cert := { m := 670, r := 87 / 100, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (397 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (114 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (731 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (833 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (479 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (141 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (161 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (171 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (213 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (126 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (287 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (106 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (143 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (178 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (42) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (327 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (44) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (274 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (153 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (46) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (62) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 168870000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 51 / 1000, 53 / 800, 333 / 4000, 51 / 500, 493 / 4000, 37 / 250],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4853 / 1000000, 7151 / 1000000, 2541 / 250000, 3473 / 250000, 2393 / 125000, 26851 / 1000000],
        B' := 32877 / 100,
        cert := { m := 657, r := 27 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (129 / 100) { m := 670, r := 0, t := 1 } 336 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i2_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_4 chain_14_P_i2_r4 = true := by
  decide +kernel

def chain_14_P_i2_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 1973,
  Dcell := 7605,
  W_lo := 25 / 16,
  W_hi := 7 / 4,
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
        Rs := [1 / 210, 23 / 2000, 53 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 89 / 1000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 22797 / 10000000, 16869 / 5000000, 8997 / 2000000, 59981 / 10000000, 3199 / 400000, 53317 / 5000000],
        B' := 73303 / 200,
        cert := { m := 733, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (83 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (283 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (233 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (221 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (309 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (481 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (137 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (323 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (269 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (419 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (883 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (643 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (25 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 10824000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 47 / 2000, 149 / 4000, 51 / 1000, 53 / 800, 333 / 4000, 51 / 500, 493 / 4000],
        ds := [1689 / 10000000, 20397 / 10000000, 33409 / 10000000, 12133 / 2500000, 14303 / 2000000, 101649 / 10000000, 138923 / 10000000, 191443 / 10000000],
        B' := 33127 / 100,
        cert := { m := 662, r := 27 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (697 / 500) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (197 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (57 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (92 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (219 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (97 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (157 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (773 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (721 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (234 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (121 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (467 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (129 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (167 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (108 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (497 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (78 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (107 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (279 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (153 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (24) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (33) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 70421000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 51 / 1000, 53 / 800, 333 / 4000, 51 / 500, 493 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4853 / 1000000, 7151 / 1000000, 2541 / 250000, 3473 / 250000, 2393 / 125000],
        B' := 8084 / 25,
        cert := { m := 646, r := 18 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (103 / 100) { m := 662, r := 0, t := 1 } 332 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (97 / 50) { m := 662, r := 0, t := 1 } 332 0 0 1),
        ((2, 10), .pdd (57 / 25) { m := 662, r := 0, t := 1 } 332 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i2_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_4 chain_14_P_i2_r5 = true := by
  decide +kernel

def chain_14_P_i2_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 25 / 16,
  W_hi := 7 / 4,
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
        Rs := [1 / 210, 17 / 1000, 4 / 125, 51 / 1000, 53 / 800, 163 / 2000, 47 / 500],
        ds := [453 / 5000000, 10651 / 10000000, 29397 / 10000000, 9641 / 2000000, 32137 / 5000000, 85699 / 10000000, 57133 / 5000000],
        B' := 67341 / 200,
        cert := { m := 673, r := 41 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (52 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (237 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (56 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (106 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (134 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (433 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (617 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (819 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (68 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (509 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (807 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (23 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (53 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (248 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (157 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 114870000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 51 / 1000, 53 / 800, 333 / 4000, 51 / 500],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4853 / 1000000, 7151 / 1000000, 2541 / 250000, 3473 / 250000],
        B' := 31563 / 100,
        cert := { m := 631, r := 13 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (31 / 20) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (161 / 50) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (357 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (659 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (747 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (128 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (67 / 2) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (204 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (477 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (32) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (427 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (279 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (681 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i2_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_4 chain_14_P_i2_r6 = true := by
  decide +kernel

def chain_14_P_i2_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 25 / 16,
  W_hi := 7 / 4,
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 51 / 1000, 53 / 800, 333 / 4000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 12133 / 2500000, 14303 / 2000000, 101649 / 10000000],
        B' := 15619 / 50,
        cert := { m := 624, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (29 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (87 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (81 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (477 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (547 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (349 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (849 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (387 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (53 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (27 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (82 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (909 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (69 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (189 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (241 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i2_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_4 chain_14_P_i2_r7 = true := by
  decide +kernel

def chain_14_P_i2_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 25 / 16,
  W_hi := 7 / 4,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 51 / 1000, 53 / 800],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4853 / 1000000, 7151 / 1000000],
        B' := 59689 / 200,
        cert := { m := 596, r := 89 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (367 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (687 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (193 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (25 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (72 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (81 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (102 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (121 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (139 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i2_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_4 chain_14_P_i2_r8 = true := by
  decide +kernel

def chain_14_P_i2_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 25 / 16,
  W_hi := 7 / 4,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 51 / 1000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4853 / 1000000],
        B' := 61291 / 200,
        cert := { m := 612, r := 91 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (73 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (399 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (153 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (212 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (71 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (16) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i2_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_4 chain_14_P_i2_r9 = true := by
  decide +kernel

def caps_14_w31_16_pairs : List (ℕ × ℕ) :=
  [(1, 80), (1, 40), (149, 4000), (101, 2000), (263, 4000), (33, 400), (81, 800), (489, 4000), (587, 4000), (703, 4000), (53, 250), (261, 1000), (0, 1)]
def caps_14_w31_16 : List ℚ := ratCapsToList caps_14_w31_16_pairs
theorem caps_14_w31_16_ok : checkRatCapsNatDyadic 14 2048 31 16 caps_14_w31_16_pairs = true := by
  decide +kernel

def chain_14_P_i3_r3 : WIntervalChainRat := {
  r := 3,
  X := 294000 / 3817,
  Dcell := 45,
  W_lo := 7 / 4,
  W_hi := 31 / 16,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000],
    B' := 16291 / 40,
    cert := { m := 814, r := 11 / 20, t := 6 }
  },
  steps := [
    {
      lamPrev := 8492800000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 43 / 2000, 17 / 500, 103 / 2000, 8 / 125, 141 / 2000, 47 / 500, 1 / 10, 2 / 15],
        ds := [453 / 5000000, 33 / 100000, 357 / 250000, 27531 / 10000000, 9177 / 2500000, 3059 / 625000, 65259 / 10000000, 21753 / 2500000, 7251 / 625000, 7777 / 250000],
        B' := 15703 / 40,
        cert := { m := 785, r := 3 / 20, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (21 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (89 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (17 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (391 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (603 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (21 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (232 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (7) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 1039900000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 11 / 400, 41 / 1000, 113 / 2000, 141 / 2000, 47 / 500, 47 / 500, 129 / 1000, 2 / 15],
        ds := [453 / 5000000, 2191 / 5000000, 24957 / 10000000, 6703 / 2000000, 44687 / 10000000, 59583 / 10000000, 19861 / 2500000, 52963 / 5000000, 19159 / 1250000, 204363 / 10000000],
        B' := 38079 / 100,
        cert := { m := 761, r := 29 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (43 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (411 / 250) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (129 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (341 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (106 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (87 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (489 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (32 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (213 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (333 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (937 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (153 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (239 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (91 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 193090000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 13 / 400, 101 / 2000, 263 / 4000, 33 / 400, 19 / 200, 489 / 4000, 259 / 2000, 277 / 2000],
        ds := [453 / 5000000, 10651 / 10000000, 28021 / 10000000, 18681 / 5000000, 6227 / 1250000, 33211 / 5000000, 88563 / 10000000, 23617 / 2000000, 157447 / 10000000, 20993 / 1000000],
        B' := 73917 / 200,
        cert := { m := 739, r := 17 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (77 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (37 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (353 / 200) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (109 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (259 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (63 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (249 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (13 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (201 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (239 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (339 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (481 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (157 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (194 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (19 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (609 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (863 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (113 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (739 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (497 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (979 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (157 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (52 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (41 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (363 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (103 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 38945000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 11 / 500, 149 / 4000, 101 / 2000, 263 / 4000, 33 / 400, 81 / 800, 489 / 4000, 587 / 4000, 703 / 4000],
        ds := [453 / 5000000, 18451 / 10000000, 35417 / 10000000, 47223 / 10000000, 14181 / 2000000, 99317 / 10000000, 68899 / 5000000, 187721 / 10000000, 263593 / 10000000, 187031 / 5000000],
        B' := 17159 / 50,
        cert := { m := 686, r := 9 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (157 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (107 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (73 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((7, 4), .pdd (171 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (139 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (39 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (126 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (228 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (187 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (303 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (117 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (239 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 896120000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 101 / 2000, 263 / 4000, 33 / 400, 81 / 800, 489 / 4000, 587 / 4000, 703 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 93 / 20000, 709 / 100000, 9931 / 1000000, 13779 / 1000000, 4693 / 250000, 26359 / 1000000, 18703 / 500000],
        B' := 8268 / 25,
        cert := { m := 661, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (77 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (167 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (351 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (361 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i3_r3_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w31_16 chain_14_P_i3_r3 = true := by
  decide +kernel

def chain_14_P_i3_r4 : WIntervalChainRat := {
  r := 4,
  X := 477750 / 289,
  Dcell := 585,
  W_lo := 7 / 4,
  W_hi := 31 / 16,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 8089 / 20,
    cert := { m := 808, r := 9 / 10, t := 6 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 47 / 2000, 37 / 1000, 107 / 2000, 69 / 1000, 29 / 400, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 447 / 250000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000],
        B' := 15543 / 40,
        cert := { m := 777, r := 3 / 20, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (231 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (64 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (89 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (211 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (459 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (77 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (583 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (289 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (499 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (39 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (33 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 355550000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 29 / 2000, 31 / 1000, 91 / 2000, 129 / 2000, 149 / 2000, 47 / 500, 53 / 500, 259 / 2000],
        ds := [453 / 5000000, 3751 / 5000000, 15013 / 5000000, 42621 / 10000000, 14207 / 2500000, 75771 / 10000000, 101029 / 10000000, 67353 / 5000000, 221347 / 10000000],
        B' := 17949 / 50,
        cert := { m := 717, r := 24 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (149 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (143 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (39 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (67 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (71 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (116 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (337 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (231 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (613 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (479 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (181 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (993 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (22 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (773 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (117 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (468 / 125) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (423 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (263 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 5185200000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 101 / 2000, 263 / 4000, 33 / 400, 81 / 800, 489 / 4000, 587 / 4000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 23251 / 5000000, 14181 / 2000000, 99317 / 10000000, 68899 / 5000000, 187721 / 10000000, 263593 / 10000000],
        B' := 6717 / 20,
        cert := { m := 671, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (397 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (114 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (741 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (169 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (971 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (121 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (143 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (163 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (35 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (217 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (257 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (293 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (108 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (291 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (181 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (214 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (67 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (451 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (561 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (157 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (473 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (637 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 190540000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 101 / 2000, 263 / 4000, 33 / 400, 81 / 800, 489 / 4000, 587 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 93 / 20000, 709 / 100000, 9931 / 1000000, 13779 / 1000000, 4693 / 250000, 26359 / 1000000],
        B' := 65837 / 200,
        cert := { m := 658, r := 37 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (13 / 10) { m := 671, r := 0, t := 1 } 336 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i3_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w31_16 chain_14_P_i3_r4 = true := by
  decide +kernel

def chain_14_P_i3_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 1973,
  Dcell := 7605,
  W_lo := 7 / 4,
  W_hi := 31 / 16,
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
        Rs := [1 / 210, 23 / 2000, 53 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 89 / 1000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 22797 / 10000000, 16869 / 5000000, 8997 / 2000000, 59981 / 10000000, 3199 / 400000, 53317 / 5000000],
        B' := 73303 / 200,
        cert := { m := 733, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (83 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (283 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (233 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (221 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (309 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (481 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (137 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (323 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (269 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (419 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (883 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (643 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (25 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 10824000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 47 / 2000, 149 / 4000, 101 / 2000, 263 / 4000, 33 / 400, 81 / 800, 489 / 4000],
        ds := [1689 / 10000000, 20397 / 10000000, 33409 / 10000000, 23251 / 5000000, 14181 / 2000000, 99317 / 10000000, 68899 / 5000000, 187721 / 10000000],
        B' := 66397 / 200,
        cert := { m := 663, r := 97 / 100, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (697 / 500) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (197 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (57 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (92 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (219 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (123 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (637 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (196 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (73 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (949 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (123 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (151 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (238 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (131 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (17) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (221 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (101 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (159 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (109 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (142 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (157 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (123 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (169 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 78004000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 101 / 2000, 263 / 4000, 33 / 400, 81 / 800, 489 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 93 / 20000, 709 / 100000, 9931 / 1000000, 13779 / 1000000, 4693 / 250000],
        B' := 12963 / 40,
        cert := { m := 648, r := 3 / 20, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 663, r := 0, t := 1 } 332 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (103 / 50) { m := 663, r := 0, t := 1 } 332 0 0 1),
        ((2, 10), .pdd (12 / 5) { m := 663, r := 0, t := 1 } 332 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i3_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w31_16 chain_14_P_i3_r5 = true := by
  decide +kernel

def chain_14_P_i3_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 7 / 4,
  W_hi := 31 / 16,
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
        Rs := [1 / 210, 17 / 1000, 4 / 125, 101 / 2000, 263 / 4000, 163 / 2000, 47 / 500],
        ds := [453 / 5000000, 10651 / 10000000, 29397 / 10000000, 9641 / 2000000, 32137 / 5000000, 85699 / 10000000, 57133 / 5000000],
        B' := 67341 / 200,
        cert := { m := 673, r := 41 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (52 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (237 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (227 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (81 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (43 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (543 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (277 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (219 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (25 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (83 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (68 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (509 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (807 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (23 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (53 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (248 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (157 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 114870000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 101 / 2000, 263 / 4000, 33 / 400, 81 / 800],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 93 / 20000, 709 / 100000, 9931 / 1000000, 13779 / 1000000],
        B' := 31621 / 100,
        cert := { m := 632, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (31 / 20) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (161 / 50) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (357 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (659 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (747 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (261 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (341 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (208 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (243 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (163 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (87 / 2) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (569 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (693 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i3_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w31_16 chain_14_P_i3_r6 = true := by
  decide +kernel

def chain_14_P_i3_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 7 / 4,
  W_hi := 31 / 16,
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 101 / 2000, 263 / 4000, 33 / 400],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 23251 / 5000000, 14181 / 2000000, 99317 / 10000000],
        B' := 3129 / 10,
        cert := { m := 625, r := 4 / 5, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (29 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (87 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (81 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (477 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (111 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (177 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (861 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (196 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (107 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (137 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (83 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (927 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (141 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (96 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (49 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i3_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w31_16 chain_14_P_i3_r7 = true := by
  decide +kernel

def chain_14_P_i3_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 7 / 4,
  W_hi := 31 / 16,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 101 / 2000, 263 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 93 / 20000, 709 / 100000],
        B' := 59761 / 200,
        cert := { m := 597, r := 61 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (367 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (687 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (193 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (127 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (73 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (82 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (103 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (49 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (141 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i3_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w31_16 chain_14_P_i3_r8 = true := by
  decide +kernel

def chain_14_P_i3_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 7 / 4,
  W_hi := 31 / 16,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 101 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 93 / 20000],
        B' := 61351 / 200,
        cert := { m := 613, r := 51 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (73 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (399 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (153 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (212 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (72 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (163 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i3_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w31_16 chain_14_P_i3_r9 = true := by
  decide +kernel

def caps_14_w17_8_pairs : List (ℕ × ℕ) :=
  [(1, 80), (1, 40), (149, 4000), (201, 4000), (261, 4000), (41, 500), (201, 2000), (97, 800), (291, 2000), (697, 4000), (421, 2000), (1037, 4000), (0, 1)]
def caps_14_w17_8 : List ℚ := ratCapsToList caps_14_w17_8_pairs
theorem caps_14_w17_8_ok : checkRatCapsNatDyadic 14 2048 17 8 caps_14_w17_8_pairs = true := by
  decide +kernel

def chain_14_P_i4_r3 : WIntervalChainRat := {
  r := 3,
  X := 3528000 / 51277,
  Dcell := 45,
  W_lo := 31 / 16,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000],
    B' := 81297 / 200,
    cert := { m := 812, r := 97 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 8492800000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 43 / 2000, 17 / 500, 103 / 2000, 8 / 125, 141 / 2000, 47 / 500, 1 / 10, 2 / 15],
        ds := [453 / 5000000, 33 / 100000, 357 / 250000, 27531 / 10000000, 9177 / 2500000, 3059 / 625000, 65259 / 10000000, 21753 / 2500000, 7251 / 625000, 7777 / 250000],
        B' := 78357 / 200,
        cert := { m := 783, r := 57 / 100, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (21 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (89 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (17 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (391 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (603 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (21 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (232 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (7) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 1039900000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 11 / 400, 41 / 1000, 113 / 2000, 141 / 2000, 47 / 500, 47 / 500, 129 / 1000, 2 / 15],
        ds := [453 / 5000000, 2191 / 5000000, 24957 / 10000000, 6703 / 2000000, 44687 / 10000000, 59583 / 10000000, 19861 / 2500000, 52963 / 5000000, 19159 / 1250000, 204363 / 10000000],
        B' := 380,
        cert := { m := 760, r := 0, t := 1 }
      },
      closures := [
        ((2, 12), .pdd (43 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (411 / 250) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (129 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (341 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (106 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (87 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (489 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (32 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (213 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (333 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (937 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (153 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (239 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (91 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 193090000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 13 / 400, 201 / 4000, 261 / 4000, 41 / 500, 19 / 200, 97 / 800, 259 / 2000, 277 / 2000],
        ds := [453 / 5000000, 10651 / 10000000, 28021 / 10000000, 18681 / 5000000, 6227 / 1250000, 33211 / 5000000, 88563 / 10000000, 23617 / 2000000, 157447 / 10000000, 20993 / 1000000],
        B' := 73759 / 200,
        cert := { m := 737, r := 59 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (77 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (37 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (353 / 200) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (109 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (259 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (63 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (251 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (82 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (81 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (481 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (86 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (487 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (159 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (787 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (77 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (617 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (437 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (57 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (739 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (127 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (161 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (52 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (41 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (363 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (103 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 38945000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 11 / 500, 149 / 4000, 201 / 4000, 261 / 4000, 41 / 500, 201 / 2000, 97 / 800, 291 / 2000, 697 / 4000],
        ds := [453 / 5000000, 18451 / 10000000, 17493 / 5000000, 5831 / 1250000, 69293 / 10000000, 98647 / 10000000, 33759 / 2500000, 92017 / 5000000, 258721 / 10000000, 14707 / 400000],
        B' := 3433 / 10,
        cert := { m := 686, r := 3 / 5, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (157 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (107 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (73 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((7, 4), .pdd (871 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (141 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (199 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (128 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (937 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (96 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (311 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (12) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (123 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 1020800000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 201 / 4000, 261 / 4000, 41 / 500, 201 / 2000, 97 / 800, 291 / 2000, 697 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4549 / 1000000, 6929 / 1000000, 1233 / 125000, 13503 / 1000000, 18403 / 1000000, 1617 / 62500, 36767 / 1000000],
        B' := 13233 / 40,
        cert := { m := 661, r := 13 / 20, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (3 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (163 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (339 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (349 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i4_r3_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w17_8 chain_14_P_i4_r3 = true := by
  decide +kernel

def chain_14_P_i4_r4 : WIntervalChainRat := {
  r := 4,
  X := 728000 / 493,
  Dcell := 585,
  W_lo := 31 / 16,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 20183 / 50,
    cert := { m := 807, r := 8 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 47 / 2000, 37 / 1000, 107 / 2000, 69 / 1000, 29 / 400, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 447 / 250000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000],
        B' := 77557 / 200,
        cert := { m := 775, r := 57 / 100, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (231 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (64 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (89 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (211 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (459 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (77 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (583 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (289 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (499 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (39 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (33 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 355550000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 29 / 2000, 31 / 1000, 91 / 2000, 129 / 2000, 149 / 2000, 47 / 500, 53 / 500, 259 / 2000],
        ds := [453 / 5000000, 3751 / 5000000, 15013 / 5000000, 42621 / 10000000, 14207 / 2500000, 75771 / 10000000, 101029 / 10000000, 67353 / 5000000, 221347 / 10000000],
        B' := 35819 / 100,
        cert := { m := 716, r := 19 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (149 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (143 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (39 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (67 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (71 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (116 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (337 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (231 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (613 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (479 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (181 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (993 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (22 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (773 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (117 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (468 / 125) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (423 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (263 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 5185200000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 201 / 4000, 261 / 4000, 41 / 500, 201 / 2000, 97 / 800, 291 / 2000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 9099 / 2000000, 69293 / 10000000, 98647 / 10000000, 33759 / 2500000, 92017 / 5000000, 258721 / 10000000],
        B' := 67167 / 200,
        cert := { m := 671, r := 67 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (397 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (114 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (373 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (851 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (489 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (123 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (29 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (33 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (177 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (22) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (26) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (148 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (22) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (148 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (369 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (87 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (171 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (461 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (287 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (161 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (243 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (327 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 212780000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 201 / 4000, 261 / 4000, 41 / 500, 201 / 2000, 97 / 800, 291 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4549 / 1000000, 6929 / 1000000, 1233 / 125000, 13503 / 1000000, 18403 / 1000000, 1617 / 62500],
        B' := 65833 / 200,
        cert := { m := 658, r := 33 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (127 / 100) { m := 671, r := 0, t := 1 } 336 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i4_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w17_8 chain_14_P_i4_r4 = true := by
  decide +kernel

def chain_14_P_i4_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 1973,
  Dcell := 7605,
  W_lo := 31 / 16,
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
        Rs := [1 / 210, 23 / 2000, 53 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 89 / 1000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 22797 / 10000000, 16869 / 5000000, 8997 / 2000000, 59981 / 10000000, 3199 / 400000, 53317 / 5000000],
        B' := 73303 / 200,
        cert := { m := 733, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (83 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (283 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (233 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (221 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (309 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (481 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (137 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (323 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (269 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (419 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (883 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (643 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (25 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 10824000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 47 / 2000, 149 / 4000, 201 / 4000, 261 / 4000, 41 / 500, 201 / 2000, 97 / 800],
        ds := [1689 / 10000000, 20397 / 10000000, 33409 / 10000000, 9099 / 2000000, 69293 / 10000000, 98647 / 10000000, 33759 / 2500000, 92017 / 5000000],
        B' := 33263 / 100,
        cert := { m := 665, r := 13 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (697 / 500) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (197 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (57 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (92 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (219 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (99 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (641 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (79 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (37 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (481 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (62 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (153 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (241 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (133 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (173 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (223 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (103 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (161 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (111 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (289 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (16) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (251 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (173 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 85498000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 201 / 4000, 261 / 4000, 41 / 500, 201 / 2000, 97 / 800],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4549 / 1000000, 6929 / 1000000, 1233 / 125000, 13503 / 1000000, 18403 / 1000000],
        B' := 64943 / 200,
        cert := { m := 649, r := 43 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (113 / 100) { m := 665, r := 0, t := 1 } 333 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (217 / 100) { m := 665, r := 0, t := 1 } 333 0 0 1),
        ((2, 10), .pdd (251 / 100) { m := 665, r := 0, t := 1 } 333 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i4_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w17_8 chain_14_P_i4_r5 = true := by
  decide +kernel

def chain_14_P_i4_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 31 / 16,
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
        Rs := [1 / 210, 17 / 1000, 4 / 125, 201 / 4000, 261 / 4000, 163 / 2000, 47 / 500],
        ds := [453 / 5000000, 10651 / 10000000, 29397 / 10000000, 9641 / 2000000, 32137 / 5000000, 85699 / 10000000, 57133 / 5000000],
        B' := 67341 / 200,
        cert := { m := 673, r := 41 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (52 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (237 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (163 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (433 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (547 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (14 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (111 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (633 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (841 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (68 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (509 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (807 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (23 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (53 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (248 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (157 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 114870000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 201 / 4000, 261 / 4000, 41 / 500, 201 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4549 / 1000000, 6929 / 1000000, 1233 / 125000, 13503 / 1000000],
        B' := 31671 / 100,
        cert := { m := 633, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (31 / 20) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (161 / 50) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (357 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (659 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (747 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (132 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (173 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (211 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (246 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (166 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (443 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (579 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (353 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i4_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w17_8 chain_14_P_i4_r6 = true := by
  decide +kernel

def chain_14_P_i4_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 31 / 16,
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 201 / 4000, 261 / 4000, 41 / 500],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 9099 / 2000000, 69293 / 10000000, 98647 / 10000000],
        B' := 62653 / 200,
        cert := { m := 626, r := 53 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (29 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (87 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (81 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (477 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (559 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (713 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (867 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (397 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (54 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (69 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (939 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (143 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (39 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (124 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i4_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w17_8 chain_14_P_i4_r7 = true := by
  decide +kernel

def chain_14_P_i4_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 31 / 16,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 201 / 4000, 261 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4549 / 1000000, 6929 / 1000000],
        B' := 7478 / 25,
        cert := { m := 598, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (367 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (687 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (193 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (64 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (147 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (33 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (209 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (249 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (143 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i4_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w17_8 chain_14_P_i4_r8 = true := by
  decide +kernel

def chain_14_P_i4_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 31 / 16,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 201 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4549 / 1000000],
        B' := 30691 / 100,
        cert := { m := 613, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (73 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (399 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (153 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (212 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (29 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (82 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i4_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w17_8 chain_14_P_i4_r9 = true := by
  decide +kernel

def caps_14_w37_16_pairs : List (ℕ × ℕ) :=
  [(1, 80), (1, 40), (149, 4000), (1, 20), (259, 4000), (13, 160), (399, 4000), (241, 2000), (289, 2000), (173, 1000), (209, 1000), (103, 400), (0, 1)]
def caps_14_w37_16 : List ℚ := ratCapsToList caps_14_w37_16_pairs
theorem caps_14_w37_16_ok : checkRatCapsNatDyadic 14 2048 37 16 caps_14_w37_16_pairs = true := by
  decide +kernel

def chain_14_P_i5_r3 : WIntervalChainRat := {
  r := 3,
  X := 88200 / 1501,
  Dcell := 45,
  W_lo := 17 / 8,
  W_hi := 37 / 16,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000],
    B' := 20269 / 50,
    cert := { m := 810, r := 19 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 8492800000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 43 / 2000, 17 / 500, 103 / 2000, 8 / 125, 141 / 2000, 47 / 500, 1 / 10, 2 / 15],
        ds := [453 / 5000000, 33 / 100000, 357 / 250000, 27531 / 10000000, 9177 / 2500000, 3059 / 625000, 65259 / 10000000, 21753 / 2500000, 7251 / 625000, 7777 / 250000],
        B' := 9767 / 25,
        cert := { m := 781, r := 9 / 25, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (21 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (89 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (17 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (391 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (603 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (21 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (232 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (7) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 1039900000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 11 / 400, 41 / 1000, 113 / 2000, 141 / 2000, 47 / 500, 47 / 500, 129 / 1000, 2 / 15],
        ds := [453 / 5000000, 2191 / 5000000, 24957 / 10000000, 6703 / 2000000, 44687 / 10000000, 59583 / 10000000, 19861 / 2500000, 52963 / 5000000, 19159 / 1250000, 204363 / 10000000],
        B' := 75779 / 200,
        cert := { m := 757, r := 79 / 100, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (43 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (411 / 250) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (129 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (341 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (106 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (87 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (489 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (32 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (213 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (333 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (937 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (153 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (239 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (91 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 193090000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 13 / 400, 1 / 20, 259 / 4000, 13 / 160, 19 / 200, 241 / 2000, 259 / 2000, 277 / 2000],
        ds := [453 / 5000000, 10651 / 10000000, 28021 / 10000000, 18681 / 5000000, 6227 / 1250000, 33211 / 5000000, 88563 / 10000000, 23617 / 2000000, 157447 / 10000000, 20993 / 1000000],
        B' := 36769 / 100,
        cert := { m := 735, r := 19 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (77 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (37 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (353 / 200) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (109 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (259 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (63 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (253 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (33 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (102 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (97 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (349 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (247 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (129 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (797 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (98 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (629 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (891 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (58 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (739 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (517 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (51 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (82 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (52 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (41 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (363 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (103 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 38945000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 11 / 500, 149 / 4000, 1 / 20, 259 / 4000, 13 / 160, 399 / 4000, 241 / 2000, 289 / 2000, 173 / 1000],
        ds := [453 / 5000000, 18451 / 10000000, 8639 / 2500000, 1843 / 400000, 13539 / 2000000, 1927 / 200000, 66963 / 5000000, 182789 / 10000000, 127187 / 5000000, 361913 / 10000000],
        B' := 68607 / 200,
        cert := { m := 686, r := 7 / 100, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (157 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (107 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (73 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((7, 4), .pdd (887 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (72 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (101 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (261 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (957 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (98 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (159 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (123 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (253 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 1150300000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 1 / 20, 259 / 4000, 13 / 160, 399 / 4000, 241 / 2000, 289 / 2000, 173 / 1000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4449 / 1000000, 6769 / 1000000, 1927 / 200000, 837 / 62500, 9139 / 500000, 25437 / 1000000, 36191 / 1000000],
        B' := 8284 / 25,
        cert := { m := 662, r := 18 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (163 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (82 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (339 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 217010000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 1 / 20, 259 / 4000, 13 / 160, 399 / 4000, 241 / 2000, 289 / 2000, 173 / 1000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4449 / 1000000, 6769 / 1000000, 1927 / 200000, 837 / 62500, 9139 / 500000, 25437 / 1000000, 36191 / 1000000],
        B' := 16527 / 50,
        cert := { m := 661, r := 2 / 25, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (83 / 100) { m := 662, r := 0, t := 1 } 332 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i5_r3_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w37_16 chain_14_P_i5_r3 = true := by
  decide +kernel

def chain_14_P_i5_r4 : WIntervalChainRat := {
  r := 4,
  X := 936000 / 703,
  Dcell := 585,
  W_lo := 17 / 8,
  W_hi := 37 / 16,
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
        Rs := [1 / 210, 2 / 195, 47 / 2000, 37 / 1000, 107 / 2000, 69 / 1000, 29 / 400, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 447 / 250000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000],
        B' := 19353 / 50,
        cert := { m := 774, r := 3 / 25, t := 2 }
      },
      closures := [
        ((3, 10), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (231 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (64 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (89 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (211 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (459 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (77 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (583 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (289 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (499 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (39 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (33 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 355550000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 29 / 2000, 31 / 1000, 91 / 2000, 259 / 4000, 149 / 2000, 47 / 500, 53 / 500, 259 / 2000],
        ds := [453 / 5000000, 3751 / 5000000, 15013 / 5000000, 42621 / 10000000, 14207 / 2500000, 75771 / 10000000, 101029 / 10000000, 67353 / 5000000, 221347 / 10000000],
        B' := 71493 / 200,
        cert := { m := 714, r := 93 / 100, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (149 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (143 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (39 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (67 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (71 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (116 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (221 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (167 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (459 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (609 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (479 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (181 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (993 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (22 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (773 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (117 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (468 / 125) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (423 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (263 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 5185200000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 1 / 20, 259 / 4000, 13 / 160, 399 / 4000, 241 / 2000, 289 / 2000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 44493 / 10000000, 13539 / 2000000, 1927 / 200000, 66963 / 5000000, 182789 / 10000000, 127187 / 5000000],
        B' := 16791 / 50,
        cert := { m := 671, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (397 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (114 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (188 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (857 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (197 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (18) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (112 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (53 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (151 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (112 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (151 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (75 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (443 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (174 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (469 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (292 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (33) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (248 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (334 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 235430000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 1 / 20, 259 / 4000, 13 / 160, 399 / 4000, 241 / 2000, 289 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4449 / 1000000, 6769 / 1000000, 1927 / 200000, 837 / 62500, 9139 / 500000, 25437 / 1000000],
        B' := 6583 / 20,
        cert := { m := 658, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (31 / 25) { m := 671, r := 0, t := 1 } 336 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i5_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w37_16 chain_14_P_i5_r4 = true := by
  decide +kernel

def chain_14_P_i5_r5 : WIntervalChainRat := {
  r := 5,
  X := 3057600 / 107,
  Dcell := 7605,
  W_lo := 17 / 8,
  W_hi := 37 / 16,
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
        Rs := [1 / 210, 23 / 2000, 53 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 89 / 1000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 22797 / 10000000, 16869 / 5000000, 8997 / 2000000, 59981 / 10000000, 3199 / 400000, 53317 / 5000000],
        B' := 2929 / 8,
        cert := { m := 732, r := 1 / 4, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (83 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (283 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (233 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (221 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (309 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (481 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (137 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (323 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (269 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (419 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (883 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (643 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (25 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 10824000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 47 / 2000, 149 / 4000, 1 / 20, 259 / 4000, 13 / 160, 399 / 4000, 241 / 2000],
        ds := [1689 / 10000000, 20397 / 10000000, 16693 / 5000000, 8903 / 2000000, 13539 / 2000000, 1927 / 200000, 66963 / 5000000, 182789 / 10000000],
        B' := 33283 / 100,
        cert := { m := 665, r := 33 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (697 / 500) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (197 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (57 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (92 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (219 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (499 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (323 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (159 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (15 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (39 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (63 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (31 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (983 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (27 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (88 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (114 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (21 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (82 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (113 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (147 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (163 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (128 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (176 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 93028000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 1 / 20, 259 / 4000, 13 / 160, 399 / 4000, 241 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4449 / 1000000, 6769 / 1000000, 1927 / 200000, 837 / 62500, 9139 / 500000],
        B' := 64983 / 200,
        cert := { m := 649, r := 83 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (113 / 100) { m := 665, r := 0, t := 1 } 333 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (217 / 100) { m := 665, r := 0, t := 1 } 333 0 0 1),
        ((2, 10), .pdd (63 / 25) { m := 665, r := 0, t := 1 } 333 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i5_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w37_16 chain_14_P_i5_r5 = true := by
  decide +kernel

def chain_14_P_i5_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 17 / 8,
  W_hi := 37 / 16,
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
        Rs := [1 / 210, 17 / 1000, 4 / 125, 1 / 20, 259 / 4000, 13 / 160, 47 / 500],
        ds := [453 / 5000000, 10651 / 10000000, 29397 / 10000000, 9641 / 2000000, 32137 / 5000000, 85699 / 10000000, 57133 / 5000000],
        B' := 67341 / 200,
        cert := { m := 673, r := 41 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (52 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (237 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (23 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (82 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (109 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (551 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (71 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (9 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (321 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (213 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (137 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (513 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (813 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (58 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (53 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (248 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (157 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 114870000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 1 / 20, 259 / 4000, 13 / 160, 399 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4449 / 1000000, 6769 / 1000000, 1927 / 200000, 837 / 62500],
        B' := 63451 / 200,
        cert := { m := 634, r := 51 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (31 / 20) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (161 / 50) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (357 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (659 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (747 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((7, 4), .pdd (169 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (451 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (59) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (719 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i5_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w37_16 chain_14_P_i5_r6 = true := by
  decide +kernel

def chain_14_P_i5_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 17 / 8,
  W_hi := 37 / 16,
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 1 / 20, 259 / 4000, 13 / 160],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 44493 / 10000000, 13539 / 2000000, 1927 / 200000],
        B' := 1255 / 4,
        cert := { m := 627, r := 1 / 2, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (29 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (87 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (81 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (477 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (563 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (359 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (873 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (161 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (11) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (14) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (171 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (957 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (29 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (99 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (253 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i5_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w37_16 chain_14_P_i5_r7 = true := by
  decide +kernel

def chain_14_P_i5_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 17 / 8,
  W_hi := 37 / 16,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 1 / 20, 259 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4449 / 1000000, 6769 / 1000000],
        B' := 7486 / 25,
        cert := { m := 598, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (367 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (687 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (193 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (129 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (74 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (167 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (106 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (126 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (29) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i5_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w37_16 chain_14_P_i5_r8 = true := by
  decide +kernel

def chain_14_P_i5_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 17 / 8,
  W_hi := 37 / 16,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 1 / 20],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4449 / 1000000],
        B' := 61413 / 200,
        cert := { m := 614, r := 13 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (73 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (399 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (153 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (212 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (73 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (33 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i5_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w37_16 chain_14_P_i5_r9 = true := by
  decide +kernel

def caps_14_w5_2_pairs : List (ℕ × ℕ) :=
  [(1, 80), (1, 40), (149, 4000), (199, 4000), (129, 2000), (323, 4000), (99, 1000), (239, 2000), (287, 2000), (43, 250), (831, 4000), (32, 125), (0, 1)]
def caps_14_w5_2 : List ℚ := ratCapsToList caps_14_w5_2_pairs
theorem caps_14_w5_2_ok : checkRatCapsNatDyadic 14 2048 5 2 caps_14_w5_2_pairs = true := by
  decide +kernel

def chain_14_P_i6_r3 : WIntervalChainRat := {
  r := 3,
  X := 56000 / 1119,
  Dcell := 45,
  W_lo := 37 / 16,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000],
    B' := 20213 / 50,
    cert := { m := 808, r := 13 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 8492800000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 43 / 2000, 17 / 500, 103 / 2000, 8 / 125, 141 / 2000, 47 / 500, 1 / 10, 2 / 15],
        ds := [453 / 5000000, 33 / 100000, 357 / 250000, 27531 / 10000000, 9177 / 2500000, 3059 / 625000, 65259 / 10000000, 21753 / 2500000, 7251 / 625000, 7777 / 250000],
        B' := 77911 / 200,
        cert := { m := 779, r := 11 / 100, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (21 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (89 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (17 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (391 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (603 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (21 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (232 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (7) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 1039900000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 11 / 400, 41 / 1000, 113 / 2000, 141 / 2000, 47 / 500, 47 / 500, 129 / 1000, 2 / 15],
        ds := [453 / 5000000, 2191 / 5000000, 24957 / 10000000, 6703 / 2000000, 44687 / 10000000, 59583 / 10000000, 19861 / 2500000, 52963 / 5000000, 19159 / 1250000, 204363 / 10000000],
        B' := 37777 / 100,
        cert := { m := 755, r := 27 / 50, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (43 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (411 / 250) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (129 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (341 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (106 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (87 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (489 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (32 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (213 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (333 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (937 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (153 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (239 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (91 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 193090000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 13 / 400, 199 / 4000, 129 / 2000, 323 / 4000, 19 / 200, 239 / 2000, 259 / 2000, 277 / 2000],
        ds := [453 / 5000000, 10651 / 10000000, 28021 / 10000000, 18681 / 5000000, 6227 / 1250000, 33211 / 5000000, 88563 / 10000000, 23617 / 2000000, 157447 / 10000000, 20993 / 1000000],
        B' := 73313 / 200,
        cert := { m := 733, r := 13 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (77 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (37 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (353 / 200) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (109 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (259 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (63 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (127 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (411 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (122 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (351 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (497 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (649 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (803 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (397 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (637 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (903 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (59 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (739 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (529 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (52 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (167 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (52 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (41 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (363 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (103 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 38945000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 11 / 500, 149 / 4000, 199 / 4000, 129 / 2000, 323 / 4000, 99 / 1000, 239 / 2000, 287 / 2000, 43 / 250],
        ds := [453 / 5000000, 18451 / 10000000, 2133 / 625000, 9101 / 2000000, 337 / 50000, 94403 / 10000000, 32801 / 2500000, 11197 / 625000, 126227 / 5000000, 179817 / 5000000],
        B' := 8566 / 25,
        cert := { m := 685, r := 7 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (157 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (107 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (73 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((7, 4), .pdd (903 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (73 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (103 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (133 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (489 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (201 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (65 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (63 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (129 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 1276600000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 129 / 2000, 323 / 4000, 99 / 1000, 239 / 2000, 287 / 2000, 43 / 250],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000, 337 / 50000, 59 / 6250, 41 / 3125, 3583 / 200000, 5049 / 200000, 35963 / 1000000],
        B' := 6619 / 20,
        cert := { m := 661, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 12), .pdd (8 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (319 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i6_r3_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w5_2 chain_14_P_i6_r3 = true := by
  decide +kernel

def chain_14_P_i6_r4 : WIntervalChainRat := {
  r := 4,
  X := 1911000 / 1579,
  Dcell := 585,
  W_lo := 37 / 16,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 80453 / 200,
    cert := { m := 804, r := 53 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 47 / 2000, 37 / 1000, 107 / 2000, 69 / 1000, 29 / 400, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 447 / 250000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000],
        B' := 38639 / 100,
        cert := { m := 772, r := 39 / 50, t := 6 }
      },
      closures := [
        ((3, 10), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (231 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (64 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (89 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (211 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (459 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (77 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (583 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (289 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (499 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (39 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (33 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 355550000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 29 / 2000, 31 / 1000, 91 / 2000, 129 / 2000, 149 / 2000, 47 / 500, 53 / 500, 259 / 2000],
        ds := [453 / 5000000, 3751 / 5000000, 15013 / 5000000, 42621 / 10000000, 14207 / 2500000, 75771 / 10000000, 101029 / 10000000, 67353 / 5000000, 221347 / 10000000],
        B' := 71359 / 200,
        cert := { m := 713, r := 59 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (149 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (143 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (39 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (67 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (71 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (116 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (337 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (231 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (613 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (479 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (181 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (993 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (22 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (773 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (117 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (468 / 125) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (423 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (263 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 5185200000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 199 / 4000, 129 / 2000, 323 / 4000, 99 / 1000, 239 / 2000, 287 / 2000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 8699 / 2000000, 337 / 50000, 94403 / 10000000, 32801 / 2500000, 11197 / 625000, 126227 / 5000000],
        B' := 16791 / 50,
        cert := { m := 671, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (397 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (114 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (757 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (863 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (248 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (183 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (227 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (269 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (153 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (114 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (307 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (191 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (226 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (357 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (48) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (597 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (337 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (507 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (683 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 259070000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 129 / 2000, 323 / 4000, 99 / 1000, 239 / 2000, 287 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 337 / 50000, 59 / 6250, 41 / 3125, 3583 / 200000, 5049 / 200000],
        B' := 6583 / 20,
        cert := { m := 658, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (61 / 50) { m := 671, r := 0, t := 1 } 336 0 0 1),
        ((1, 12), .pdd (27 / 20) { m := 671, r := 0, t := 1 } 336 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i6_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w5_2 chain_14_P_i6_r4 = true := by
  decide +kernel

def chain_14_P_i6_r5 : WIntervalChainRat := {
  r := 5,
  X := 298116000 / 11477,
  Dcell := 7605,
  W_lo := 37 / 16,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 79023 / 200,
    cert := { m := 790, r := 23 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 53 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 89 / 1000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 22797 / 10000000, 16869 / 5000000, 8997 / 2000000, 59981 / 10000000, 3199 / 400000, 53317 / 5000000],
        B' := 73091 / 200,
        cert := { m := 730, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (83 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (283 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (233 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (221 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (309 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (481 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (137 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (323 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (269 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (419 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (883 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (643 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (25 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 10824000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 47 / 2000, 149 / 4000, 199 / 4000, 129 / 2000, 323 / 4000, 99 / 1000, 239 / 2000],
        ds := [1689 / 10000000, 20397 / 10000000, 16479 / 5000000, 8789 / 2000000, 337 / 50000, 94403 / 10000000, 32801 / 2500000, 11197 / 625000],
        B' := 1664 / 5,
        cert := { m := 665, r := 3 / 5, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (697 / 500) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (197 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (57 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (92 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (219 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (251 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (13 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (801 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (151 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (981 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (127 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (78 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (249 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (137 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (89 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (231 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (107 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (231 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (30) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (167 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (131 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (36) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 101920000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 129 / 2000, 323 / 4000, 99 / 1000, 239 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 337 / 50000, 59 / 6250, 41 / 3125, 3583 / 200000],
        B' := 16243 / 50,
        cert := { m := 649, r := 18 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (11 / 10) { m := 665, r := 0, t := 1 } 333 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (211 / 100) { m := 665, r := 0, t := 1 } 333 0 0 1),
        ((2, 10), .pdd (49 / 20) { m := 665, r := 0, t := 1 } 333 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i6_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w5_2 chain_14_P_i6_r5 = true := by
  decide +kernel

def chain_14_P_i6_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 37 / 16,
  W_hi := 5 / 2,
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
        Rs := [1 / 210, 17 / 1000, 4 / 125, 199 / 4000, 129 / 2000, 323 / 4000, 47 / 500],
        ds := [453 / 5000000, 10651 / 10000000, 29397 / 10000000, 9641 / 2000000, 32137 / 5000000, 85699 / 10000000, 57133 / 5000000],
        B' := 67341 / 200,
        cert := { m := 673, r := 41 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (52 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (237 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (58 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (439 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (277 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (143 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (453 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (323 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (429 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (139 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (519 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (823 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (117 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (53 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (248 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (157 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 114870000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 129 / 2000, 323 / 4000, 99 / 1000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 337 / 50000, 59 / 6250, 41 / 3125],
        B' := 31773 / 100,
        cert := { m := 635, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (31 / 20) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (161 / 50) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (357 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (659 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (747 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((7, 4), .pdd (172 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (459 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (601 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (366 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i6_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w5_2 chain_14_P_i6_r6 = true := by
  decide +kernel

def chain_14_P_i6_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 37 / 16,
  W_hi := 5 / 2,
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 199 / 4000, 129 / 2000, 323 / 4000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 8699 / 2000000, 337 / 50000, 94403 / 10000000],
        B' := 7852 / 25,
        cert := { m := 628, r := 4 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (29 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (87 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (81 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (477 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (567 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (723 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (879 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (811 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (111 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (141 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (86 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (97 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (147 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (201 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (128 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i6_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w5_2 chain_14_P_i6_r7 = true := by
  decide +kernel

def chain_14_P_i6_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 37 / 16,
  W_hi := 5 / 2,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 129 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 337 / 50000],
        B' := 2397 / 8,
        cert := { m := 599, r := 1 / 4, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (367 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (687 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (193 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (13) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (213 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (127 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (146 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i6_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w5_2 chain_14_P_i6_r8 = true := by
  decide +kernel

def chain_14_P_i6_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 37 / 16,
  W_hi := 5 / 2,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000],
        B' := 12289 / 40,
        cert := { m := 614, r := 9 / 20, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (73 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (399 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (153 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (212 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (147 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (83 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i6_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w5_2 chain_14_P_i6_r9 = true := by
  decide +kernel

def caps_14_w47_16_pairs : List (ℕ × ℕ) :=
  [(1, 80), (1, 40), (149, 4000), (199, 4000), (127, 2000), (319, 4000), (391, 4000), (59, 500), (283, 2000), (679, 4000), (821, 4000), (1013, 4000), (0, 1)]
def caps_14_w47_16 : List ℚ := ratCapsToList caps_14_w47_16_pairs
theorem caps_14_w47_16_ok : checkRatCapsNatDyadic 14 2048 47 16 caps_14_w47_16_pairs = true := by
  decide +kernel

def chain_14_P_i7_r3 : WIntervalChainRat := {
  r := 3,
  X := 42000 / 979,
  Dcell := 45,
  W_lo := 5 / 2,
  W_hi := 47 / 16,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000],
    B' := 20159 / 50,
    cert := { m := 806, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 8492800000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 43 / 2000, 17 / 500, 103 / 2000, 8 / 125, 141 / 2000, 47 / 500, 1 / 10, 2 / 15],
        ds := [453 / 5000000, 33 / 100000, 357 / 250000, 27531 / 10000000, 9177 / 2500000, 3059 / 625000, 65259 / 10000000, 21753 / 2500000, 7251 / 625000, 7777 / 250000],
        B' := 9712 / 25,
        cert := { m := 776, r := 24 / 25, t := 6 }
      },
      closures := [
        ((3, 10), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (21 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (89 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (17 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (391 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (603 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (21 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (232 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (7) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 1039900000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 11 / 400, 41 / 1000, 113 / 2000, 141 / 2000, 47 / 500, 47 / 500, 129 / 1000, 2 / 15],
        ds := [453 / 5000000, 2191 / 5000000, 24957 / 10000000, 6703 / 2000000, 44687 / 10000000, 59583 / 10000000, 19861 / 2500000, 52963 / 5000000, 19159 / 1250000, 204363 / 10000000],
        B' := 75339 / 200,
        cert := { m := 753, r := 39 / 100, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (43 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (411 / 250) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (129 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (341 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (106 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (87 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (489 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (32 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (213 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (333 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (937 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (153 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (239 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (91 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 193090000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 13 / 400, 199 / 4000, 127 / 2000, 319 / 4000, 19 / 200, 59 / 500, 259 / 2000, 277 / 2000],
        ds := [453 / 5000000, 10651 / 10000000, 28021 / 10000000, 18681 / 5000000, 6227 / 1250000, 33211 / 5000000, 88563 / 10000000, 23617 / 2000000, 157447 / 10000000, 20993 / 1000000],
        B' := 73097 / 200,
        cert := { m := 730, r := 97 / 100, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (77 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (37 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (353 / 200) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (109 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (259 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (63 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (127 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (411 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (122 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (361 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (511 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (667 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (33 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (102 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (327 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (927 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (121 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (739 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (137 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (54 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (87 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (52 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (41 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (363 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (103 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 38945000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 11 / 500, 149 / 4000, 199 / 4000, 127 / 2000, 319 / 4000, 391 / 4000, 59 / 500, 283 / 2000, 679 / 4000],
        ds := [453 / 5000000, 18451 / 10000000, 2133 / 625000, 9101 / 2000000, 62281 / 10000000, 93103 / 10000000, 127787 / 10000000, 8737 / 500000, 48781 / 2000000, 351677 / 10000000],
        B' := 34297 / 100,
        cert := { m := 685, r := 47 / 50, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (157 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (107 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (73 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((7, 4), .pdd (233 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (151 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (213 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (137 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (51 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (21) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (34) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (66 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (27) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 1560800000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 127 / 2000, 319 / 4000, 391 / 4000, 59 / 500, 283 / 2000, 679 / 4000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000, 1557 / 250000, 931 / 100000, 6389 / 500000, 8737 / 500000, 2439 / 100000, 35167 / 1000000],
        B' := 8282 / 25,
        cert := { m := 662, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (77 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (151 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (63 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 293810000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 127 / 2000, 319 / 4000, 391 / 4000, 59 / 500, 283 / 2000, 679 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 1557 / 250000, 931 / 100000, 6389 / 500000, 8737 / 500000, 2439 / 100000, 35167 / 1000000],
        B' := 16523 / 50,
        cert := { m := 660, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (77 / 100) { m := 662, r := 0, t := 1 } 332 0 0 1),
        ((1, 12), .pdd (89 / 100) { m := 662, r := 0, t := 1 } 332 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i7_r3_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w47_16 chain_14_P_i7_r3 = true := by
  decide +kernel

def chain_14_P_i7_r4 : WIntervalChainRat := {
  r := 4,
  X := 15288000 / 13711,
  Dcell := 585,
  W_lo := 5 / 2,
  W_hi := 47 / 16,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 40169 / 100,
    cert := { m := 803, r := 19 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 47 / 2000, 37 / 1000, 107 / 2000, 69 / 1000, 29 / 400, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 447 / 250000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000],
        B' := 77163 / 200,
        cert := { m := 771, r := 63 / 100, t := 6 }
      },
      closures := [
        ((3, 10), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (231 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (64 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (89 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (211 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (459 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (77 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (583 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (289 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (499 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (39 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (33 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 355550000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 29 / 2000, 31 / 1000, 91 / 2000, 127 / 2000, 149 / 2000, 47 / 500, 53 / 500, 259 / 2000],
        ds := [453 / 5000000, 3751 / 5000000, 15013 / 5000000, 42621 / 10000000, 14207 / 2500000, 75771 / 10000000, 101029 / 10000000, 67353 / 5000000, 221347 / 10000000],
        B' := 17811 / 50,
        cert := { m := 712, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (149 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (143 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (39 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (67 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (71 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (116 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (173 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (19 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (63 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (479 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (181 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (993 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (22 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (773 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (117 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (468 / 125) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (423 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (263 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 5185200000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 199 / 4000, 127 / 2000, 319 / 4000, 391 / 4000, 59 / 500, 283 / 2000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 8699 / 2000000, 62281 / 10000000, 93103 / 10000000, 127787 / 10000000, 8737 / 500000, 48781 / 2000000],
        B' := 67299 / 200,
        cert := { m := 672, r := 99 / 100, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (397 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (114 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (757 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (863 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (248 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (94 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (233 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (138 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (157 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (118 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (317 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (79 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (233 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (369 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (497 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (619 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (176 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (53) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (357 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 309740000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 127 / 2000, 319 / 4000, 391 / 4000, 59 / 500, 283 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 1557 / 250000, 931 / 100000, 6389 / 500000, 8737 / 500000, 2439 / 100000],
        B' := 32983 / 100,
        cert := { m := 659, r := 33 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (5 / 4) { m := 672, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (69 / 50) { m := 672, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i7_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w47_16 chain_14_P_i7_r4 = true := by
  decide +kernel

def chain_14_P_i7_r5 : WIntervalChainRat := {
  r := 5,
  X := 119246400 / 4873,
  Dcell := 7605,
  W_lo := 5 / 2,
  W_hi := 47 / 16,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 3947 / 10,
    cert := { m := 789, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 53 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 89 / 1000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 22797 / 10000000, 16869 / 5000000, 8997 / 2000000, 59981 / 10000000, 3199 / 400000, 53317 / 5000000],
        B' := 9126 / 25,
        cert := { m := 730, r := 2 / 25, t := 2 }
      },
      closures := [
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (83 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (283 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (233 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (221 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (309 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (481 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (137 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (323 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (269 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (419 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (883 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (643 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (25 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 10824000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 47 / 2000, 149 / 4000, 199 / 4000, 127 / 2000, 319 / 4000, 391 / 4000, 59 / 500],
        ds := [1689 / 10000000, 20397 / 10000000, 16479 / 5000000, 8789 / 2000000, 62281 / 10000000, 93103 / 10000000, 127787 / 10000000, 8737 / 500000],
        B' := 33339 / 100,
        cert := { m := 666, r := 39 / 50, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (697 / 500) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (197 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (57 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (92 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (219 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (251 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (13 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (801 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (194 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (101 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (131 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (161 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (51 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (141 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (183 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (237 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (11) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (173 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (119 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (309 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (173 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (271 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (373 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 117720000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 127 / 2000, 319 / 4000, 391 / 4000, 59 / 500],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 1557 / 250000, 931 / 100000, 6389 / 500000, 8737 / 500000],
        B' := 65091 / 200,
        cert := { m := 650, r := 91 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (113 / 100) { m := 666, r := 0, t := 1 } 334 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (109 / 50) { m := 666, r := 0, t := 1 } 334 0 0 1),
        ((2, 10), .pdd (63 / 25) { m := 666, r := 0, t := 1 } 334 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i7_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w47_16 chain_14_P_i7_r5 = true := by
  decide +kernel

def chain_14_P_i7_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 5 / 2,
  W_hi := 47 / 16,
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
        Rs := [1 / 210, 17 / 1000, 4 / 125, 199 / 4000, 127 / 2000, 319 / 4000, 47 / 500],
        ds := [453 / 5000000, 10651 / 10000000, 29397 / 10000000, 9641 / 2000000, 32137 / 5000000, 85699 / 10000000, 57133 / 5000000],
        B' := 67341 / 200,
        cert := { m := 673, r := 41 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (52 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (237 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (58 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (439 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (277 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (147 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (233 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (166 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (441 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (57 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (533 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (169 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (121 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (53 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (248 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (157 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 114870000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 127 / 2000, 319 / 4000, 391 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 1557 / 250000, 931 / 100000, 6389 / 500000],
        B' := 63713 / 200,
        cert := { m := 637, r := 13 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (31 / 20) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (161 / 50) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (357 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (659 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (747 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((7, 4), .pdd (71 / 2) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (237 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (62) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (378 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i7_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w47_16 chain_14_P_i7_r6 = true := by
  decide +kernel

def chain_14_P_i7_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 5 / 2,
  W_hi := 47 / 16,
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 199 / 4000, 127 / 2000, 319 / 4000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 8699 / 2000000, 62281 / 10000000, 93103 / 10000000],
        B' := 31473 / 100,
        cert := { m := 629, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (29 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (87 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (81 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (477 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (567 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (723 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (879 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (833 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (57 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (29 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (177 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (199 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (151 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (103 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (263 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i7_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w47_16 chain_14_P_i7_r7 = true := by
  decide +kernel

def chain_14_P_i7_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 5 / 2,
  W_hi := 47 / 16,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 127 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 1557 / 250000],
        B' := 15009 / 50,
        cert := { m := 600, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (367 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (687 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (193 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (13) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (219 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (261 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (30) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i7_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w47_16 chain_14_P_i7_r8 = true := by
  decide +kernel

def chain_14_P_i7_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 5 / 2,
  W_hi := 47 / 16,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000],
        B' := 12289 / 40,
        cert := { m := 614, r := 9 / 20, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (73 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (399 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (153 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (212 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (147 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (83 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i7_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w47_16 chain_14_P_i7_r9 = true := by
  decide +kernel

def caps_14_w15_4_pairs : List (ℕ × ℕ) :=
  [(1, 80), (1, 40), (149, 4000), (199, 4000), (253, 4000), (39, 500), (383, 4000), (231, 2000), (111, 800), (333, 2000), (403, 2000), (997, 4000), (0, 1)]
def caps_14_w15_4 : List ℚ := ratCapsToList caps_14_w15_4_pairs
theorem caps_14_w15_4_ok : checkRatCapsNatDyadic 14 2048 15 4 caps_14_w15_4_pairs = true := by
  decide +kernel

def chain_14_P_i8_r3 : WIntervalChainRat := {
  r := 3,
  X := 19600 / 641,
  Dcell := 45,
  W_lo := 47 / 16,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10, 2 / 15],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000, 7777 / 250000],
    B' := 40081 / 100,
    cert := { m := 801, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 8492800000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 43 / 2000, 17 / 500, 103 / 2000, 8 / 125, 141 / 2000, 47 / 500, 1 / 10, 2 / 15],
        ds := [453 / 5000000, 33 / 100000, 357 / 250000, 27531 / 10000000, 9177 / 2500000, 3059 / 625000, 65259 / 10000000, 21753 / 2500000, 7251 / 625000, 7777 / 250000],
        B' := 38611 / 100,
        cert := { m := 772, r := 11 / 50, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (21 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (89 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (17 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (391 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (603 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (21 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (232 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (7) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 1039900000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 11 / 400, 41 / 1000, 113 / 2000, 141 / 2000, 47 / 500, 47 / 500, 129 / 1000, 2 / 15],
        ds := [453 / 5000000, 2191 / 5000000, 24957 / 10000000, 6703 / 2000000, 44687 / 10000000, 59583 / 10000000, 19861 / 2500000, 52963 / 5000000, 19159 / 1250000, 204363 / 10000000],
        B' := 14973 / 40,
        cert := { m := 748, r := 13 / 20, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (43 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (411 / 250) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (129 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (341 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (106 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (87 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (489 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (32 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (213 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (333 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (937 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (153 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (239 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (91 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 193090000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 13 / 400, 199 / 4000, 253 / 4000, 39 / 500, 19 / 200, 231 / 2000, 259 / 2000, 277 / 2000],
        ds := [453 / 5000000, 10651 / 10000000, 28021 / 10000000, 18681 / 5000000, 6227 / 1250000, 33211 / 5000000, 88563 / 10000000, 23617 / 2000000, 157447 / 10000000, 20993 / 1000000],
        B' := 72623 / 200,
        cert := { m := 726, r := 23 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (77 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (37 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (353 / 200) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (109 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (259 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (63 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (127 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (411 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (122 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (363 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (257 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (168 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (831 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (427 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (137 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (971 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (127 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (739 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (291 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (23 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (92 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (52 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (41 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (363 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (103 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 38945000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 11 / 500, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 383 / 4000, 231 / 2000, 111 / 800, 333 / 2000],
        ds := [453 / 5000000, 18451 / 10000000, 2133 / 625000, 9101 / 2000000, 61013 / 10000000, 83329 / 10000000, 2467 / 200000, 16687 / 1000000, 59107 / 2500000, 338793 / 10000000],
        B' := 68513 / 200,
        cert := { m := 685, r := 13 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (157 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (107 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (73 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((7, 4), .pdd (49 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (159 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (112 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (289 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (109 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (223 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (181 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (141 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (289 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 2067900000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 383 / 4000, 231 / 2000, 111 / 800, 333 / 2000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2467 / 200000, 16687 / 1000000, 11821 / 500000, 33879 / 1000000],
        B' := 2647 / 8,
        cert := { m := 661, r := 3 / 4, t := 6 }
      },
      closures := [
        ((1, 12), .pdd (29 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .pdd (159 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (14 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (147 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (323 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i8_r3_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w15_4 chain_14_P_i8_r3 = true := by
  decide +kernel

def chain_14_P_i8_r4 : WIntervalChainRat := {
  r := 4,
  X := 2866500 / 3607,
  Dcell := 585,
  W_lo := 47 / 16,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 9983 / 25,
    cert := { m := 798, r := 16 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 47 / 2000, 37 / 1000, 107 / 2000, 69 / 1000, 29 / 400, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 447 / 250000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000],
        B' := 76689 / 200,
        cert := { m := 766, r := 89 / 100, t := 6 }
      },
      closures := [
        ((3, 10), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (231 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (64 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (89 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (211 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (459 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (77 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (583 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (289 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (499 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (39 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (33 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 355550000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 29 / 2000, 31 / 1000, 91 / 2000, 253 / 4000, 149 / 2000, 47 / 500, 53 / 500, 259 / 2000],
        ds := [453 / 5000000, 3751 / 5000000, 15013 / 5000000, 42621 / 10000000, 14207 / 2500000, 75771 / 10000000, 101029 / 10000000, 67353 / 5000000, 221347 / 10000000],
        B' := 7077 / 20,
        cert := { m := 707, r := 7 / 10, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (149 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (143 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (39 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (67 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (71 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (116 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (231 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (87 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (239 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (317 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (479 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (181 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (993 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (22 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (773 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (117 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (468 / 125) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (423 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (263 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 5185200000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 383 / 4000, 231 / 2000, 111 / 800],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 8699 / 2000000, 61013 / 10000000, 83329 / 10000000, 2467 / 200000, 16687 / 1000000, 59107 / 2500000],
        B' := 67167 / 200,
        cert := { m := 671, r := 67 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (397 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (114 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (757 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (863 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (248 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (197 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (49 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (289 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (329 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (124 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (167 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (83 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (49) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (196 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (264 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (657 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (187 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (282 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (76) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 395340000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 383 / 4000, 231 / 2000, 111 / 800],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2467 / 200000, 16687 / 1000000, 11821 / 500000],
        B' := 65833 / 200,
        cert := { m := 658, r := 33 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (111 / 100) { m := 671, r := 0, t := 1 } 336 0 0 1),
        ((1, 12), .pdd (31 / 25) { m := 671, r := 0, t := 1 } 336 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i8_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w15_4 chain_14_P_i8_r4 = true := by
  decide +kernel

def chain_14_P_i8_r5 : WIntervalChainRat := {
  r := 5,
  X := 596232000 / 28867,
  Dcell := 7605,
  W_lo := 47 / 16,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 39351 / 100,
    cert := { m := 787, r := 1 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 53 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 89 / 1000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 22797 / 10000000, 16869 / 5000000, 8997 / 2000000, 59981 / 10000000, 3199 / 400000, 53317 / 5000000],
        B' := 7277 / 20,
        cert := { m := 727, r := 7 / 10, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (83 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (283 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (233 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (221 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (309 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (481 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (137 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (323 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (269 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (419 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (883 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (643 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (25 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 10824000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 47 / 2000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 383 / 4000, 231 / 2000],
        ds := [1689 / 10000000, 20397 / 10000000, 16479 / 5000000, 8789 / 2000000, 61013 / 10000000, 83329 / 10000000, 2467 / 200000, 16687 / 1000000],
        B' := 66739 / 200,
        cert := { m := 667, r := 39 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (697 / 500) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (197 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (57 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (92 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (219 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (251 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (13 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (801 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (781 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (51 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (131 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (81 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (107 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (147 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (96 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (124 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 4), .pdd (58 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (91 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (65 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (92 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (144 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (198 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 145650000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 383 / 4000, 231 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2467 / 200000, 16687 / 1000000],
        B' := 8144 / 25,
        cert := { m := 651, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (111 / 100) { m := 667, r := 0, t := 1 } 334 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (213 / 100) { m := 667, r := 0, t := 1 } 334 0 0 1),
        ((2, 10), .pdd (247 / 100) { m := 667, r := 0, t := 1 } 334 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i8_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w15_4 chain_14_P_i8_r5 = true := by
  decide +kernel

def chain_14_P_i8_r6 : WIntervalChainRat := {
  r := 6,
  X := 7751016000 / 16213,
  Dcell := 98865,
  W_lo := 47 / 16,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000],
    B' := 38299 / 100,
    cert := { m := 765, r := 49 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 93567000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 4 / 125, 199 / 4000, 253 / 4000, 39 / 500, 47 / 500],
        ds := [453 / 5000000, 10651 / 10000000, 29397 / 10000000, 9641 / 2000000, 32137 / 5000000, 85699 / 10000000, 57133 / 5000000],
        B' := 33607 / 100,
        cert := { m := 672, r := 7 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (52 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (237 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (58 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (439 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (277 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (74 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (469 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (669 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (222 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (559 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (177 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (63 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (53 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (248 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (157 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 114870000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 383 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2467 / 200000],
        B' := 3191 / 10,
        cert := { m := 638, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (73 / 50) { m := 672, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (149 / 50) { m := 672, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (167 / 50) { m := 672, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (151 / 25) { m := 672, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (173 / 25) { m := 672, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((7, 4), .pdd (154 / 5) { m := 672, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (43) { m := 672, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (289 / 5) { m := 672, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (719 / 10) { m := 672, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i8_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w15_4 chain_14_P_i8_r6 = true := by
  decide +kernel

def chain_14_P_i8_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 47 / 16,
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 8699 / 2000000, 61013 / 10000000, 83329 / 10000000],
        B' := 6313 / 20,
        cert := { m := 631, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (29 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (87 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (81 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (477 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (567 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (723 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (879 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (839 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (23 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (73 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (52 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (79 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (108 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (138 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i8_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w15_4 chain_14_P_i8_r7 = true := by
  decide +kernel

def chain_14_P_i8_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 47 / 16,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000],
        B' := 12013 / 40,
        cert := { m := 600, r := 13 / 20, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (367 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (687 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (193 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (13) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (221 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (263 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (151 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i8_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w15_4 chain_14_P_i8_r8 = true := by
  decide +kernel

def chain_14_P_i8_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 47 / 16,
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000],
        B' := 12289 / 40,
        cert := { m := 614, r := 9 / 20, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (73 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (399 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (153 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (212 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (147 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (83 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i8_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w15_4 chain_14_P_i8_r9 = true := by
  decide +kernel

def chain_14_P_i9_r3 : WIntervalChainRat := {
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
        Rs := [1 / 210, 2 / 195, 43 / 2000, 17 / 500, 103 / 2000, 8 / 125, 141 / 2000, 47 / 500, 1 / 10, 2 / 15],
        ds := [453 / 5000000, 33 / 100000, 357 / 250000, 27531 / 10000000, 9177 / 2500000, 3059 / 625000, 65259 / 10000000, 21753 / 2500000, 7251 / 625000, 7777 / 250000],
        B' := 76419 / 200,
        cert := { m := 764, r := 19 / 100, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (21 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (89 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (329 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (17 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (391 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (603 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (21 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (232 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (7) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 1039900000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 11 / 400, 41 / 1000, 113 / 2000, 141 / 2000, 377 / 4000, 47 / 500, 129 / 1000, 2 / 15],
        ds := [453 / 5000000, 2191 / 5000000, 24957 / 10000000, 6703 / 2000000, 44687 / 10000000, 59583 / 10000000, 19861 / 2500000, 52963 / 5000000, 19159 / 1250000, 204363 / 10000000],
        B' := 37031 / 100,
        cert := { m := 740, r := 31 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (43 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (411 / 250) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (129 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (341 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (106 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (87 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (489 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (32 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (213 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (333 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (937 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (33 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (152 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (19 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (15 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (91 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 193090000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 17 / 1000, 13 / 400, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 277 / 2000],
        ds := [453 / 5000000, 10651 / 10000000, 28021 / 10000000, 18681 / 5000000, 6227 / 1250000, 33211 / 5000000, 88563 / 10000000, 23617 / 2000000, 157447 / 10000000, 20993 / 1000000],
        B' := 3591 / 10,
        cert := { m := 718, r := 1 / 5, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (77 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (37 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (353 / 200) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (109 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (259 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (63 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (127 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (411 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (122 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (363 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (257 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (168 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (831 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (427 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (137 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (971 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (127 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (619 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (61 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (98 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (52 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (41 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (363 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (103 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 38945000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 11 / 500, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200, 323 / 2000],
        ds := [453 / 5000000, 18451 / 10000000, 2133 / 625000, 9101 / 2000000, 61013 / 10000000, 83329 / 10000000, 111951 / 10000000, 155421 / 10000000, 109109 / 5000000, 157129 / 5000000],
        B' := 68163 / 200,
        cert := { m := 681, r := 63 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (157 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (107 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (5 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (73 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((9, 3), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (243 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (197 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 3), .pdd (157 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((10, 4), .pdd (321 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 2857400000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200, 323 / 2000],
        ds := [3609 / 10000000, 21387 / 10000000, 30499 / 10000000, 8699 / 2000000, 61013 / 10000000, 83329 / 10000000, 111951 / 10000000, 155421 / 10000000, 109109 / 5000000, 157129 / 5000000],
        B' := 33121 / 100,
        cert := { m := 662, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (143 / 100) { m := 681, r := 3 / 5, t := 2 } 341 1 1 10),
        ((1, 13), .pdd (157 / 100) { m := 681, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (251 / 100) { m := 681, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (133 / 50) { m := 681, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (59 / 20) { m := 681, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 724470000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200, 323 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000, 7771 / 500000, 21821 / 1000000, 1257 / 40000],
        B' := 65661 / 200,
        cert := { m := 656, r := 61 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (313 / 500) { m := 662, r := 0, t := 1 } 332 0 0 1),
        ((1, 12), .pdd (92 / 125) { m := 662, r := 0, t := 1 } 332 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i9_r3_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_1 chain_14_P_i9_r3 = true := by
  decide +kernel

def chain_14_P_i9_r4 : WIntervalChainRat := {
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
        Rs := [1 / 210, 2 / 195, 47 / 2000, 37 / 1000, 107 / 2000, 69 / 1000, 29 / 400, 47 / 500, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 447 / 250000, 2727 / 1000000, 909 / 250000, 48481 / 10000000, 32321 / 5000000, 8619 / 1000000, 114921 / 10000000],
        B' := 37943 / 100,
        cert := { m := 758, r := 43 / 50, t := 6 }
      },
      closures := [
        ((3, 10), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (231 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (64 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (89 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (211 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (16 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (459 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (223 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (77 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (583 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (289 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (499 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (39 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (33 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 355550000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 29 / 2000, 31 / 1000, 91 / 2000, 253 / 4000, 149 / 2000, 377 / 4000, 53 / 500, 259 / 2000],
        ds := [453 / 5000000, 3751 / 5000000, 15013 / 5000000, 42621 / 10000000, 14207 / 2500000, 75771 / 10000000, 101029 / 10000000, 67353 / 5000000, 221347 / 10000000],
        B' := 69967 / 200,
        cert := { m := 699, r := 67 / 100, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (149 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (143 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 7), .pdd (39 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (67 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (71 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (116 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (231 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (87 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (239 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (317 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (479 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (181 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (993 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (437 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (192 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (58 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (468 / 125) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (423 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (263 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (119 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 5185200000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 8699 / 2000000, 61013 / 10000000, 83329 / 10000000, 111951 / 10000000, 155421 / 10000000, 109109 / 5000000],
        B' := 66711 / 200,
        cert := { m := 667, r := 11 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (49 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (229 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (13 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (397 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (114 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (757 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (863 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (248 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (197 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (49 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (289 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (329 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (417 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (281 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (699 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 3), .pdd (204 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 4), .pdd (123 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((9, 5), .pdd (414 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 506710000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000, 7771 / 500000, 21821 / 1000000],
        B' := 32689 / 100,
        cert := { m := 653, r := 39 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (841 / 1000) { m := 667, r := 0, t := 1 } 334 0 0 1),
        ((1, 12), .pdd (963 / 1000) { m := 667, r := 0, t := 1 } 334 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i9_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_1 chain_14_P_i9_r4 = true := by
  decide +kernel

def chain_14_P_i9_r5 : WIntervalChainRat := {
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
        Rs := [1 / 210, 23 / 2000, 53 / 2000, 41 / 1000, 107 / 2000, 141 / 2000, 89 / 1000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 22797 / 10000000, 16869 / 5000000, 8997 / 2000000, 59981 / 10000000, 3199 / 400000, 53317 / 5000000],
        B' := 71967 / 200,
        cert := { m := 719, r := 67 / 100, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (181 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (83 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (111 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .pdd (283 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (233 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (221 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (309 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (481 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (137 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (323 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (269 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (419 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (273 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (531 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (883 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (643 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (25 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 10824000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 47 / 2000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000],
        ds := [1689 / 10000000, 20397 / 10000000, 16479 / 5000000, 8789 / 2000000, 61013 / 10000000, 83329 / 10000000, 111951 / 10000000, 155421 / 10000000],
        B' := 66171 / 200,
        cert := { m := 661, r := 71 / 100, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (697 / 500) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (197 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (57 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (92 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (219 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (251 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (13 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (801 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (781 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (51 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (131 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (81 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (107 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (147 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (96 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (124 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (189 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (26) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (169 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 4), .pdd (39 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 5), .pdd (153 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((8, 6), .pdd (421 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i9_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_1 chain_14_P_i9_r5 = true := by
  decide +kernel

def chain_14_P_i9_r6 : WIntervalChainRat := {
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
        Rs := [1 / 210, 17 / 1000, 4 / 125, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000],
        ds := [453 / 5000000, 10651 / 10000000, 29397 / 10000000, 3031 / 625000, 32331 / 5000000, 10777 / 1250000, 22991 / 2000000],
        B' := 3327 / 10,
        cert := { m := 665, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (7 / 4) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .pdd (52 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 8), .pdd (179 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (237 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (58 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (331 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (439 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .pdd (277 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 6), .pdd (74 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (469 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (669 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .pdd (222 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 5), .pdd (299 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (559 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (177 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (63 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 5), .pdd (527 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 6), .pdd (493 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((7, 7), .pdd (78 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    },
    {
      lamPrev := 112140000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000],
        B' := 12663 / 40,
        cert := { m := 633, r := 3 / 20, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (53 / 50) { m := 665, r := 0, t := 1 } 333 0 0 1),
        ((1, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (2) { m := 665, r := 0, t := 1 } 333 0 0 1),
        ((2, 10), .pdd (117 / 50) { m := 665, r := 0, t := 1 } 333 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (96 / 25) { m := 665, r := 0, t := 1 } 333 0 0 1),
        ((3, 9), .pdd (93 / 20) { m := 665, r := 0, t := 1 } 333 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i9_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_1 chain_14_P_i9_r6 = true := by
  decide +kernel

def chain_14_P_i9_r7 : WIntervalChainRat := {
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 8699 / 2000000, 61013 / 10000000, 83329 / 10000000],
        B' := 1573 / 5,
        cert := { m := 629, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (29 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 9), .pdd (87 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (41 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (333 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (81 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .pdd (477 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (567 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (723 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (879 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (839 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (23 / 2) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (73 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((6, 5), .pdd (52 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 6), .pdd (79 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 7), .pdd (108 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((6, 8), .pdd (138 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1)
      ]
    }
  ]
}

theorem chain_14_P_i9_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_1 chain_14_P_i9_r7 = true := by
  decide +kernel

def chain_14_P_i9_r8 : WIntervalChainRat := {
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000],
        B' := 12013 / 40,
        cert := { m := 600, r := 13 / 20, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (79 / 50) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (83 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (367 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (687 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (193 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (13) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (149 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .pdd (84 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((5, 6), .pdd (221 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 7), .pdd (263 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 8), .pdd (151 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((5, 9), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i9_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_1 chain_14_P_i9_r8 = true := by
  decide +kernel

def chain_14_P_i9_r9 : WIntervalChainRat := {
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000],
        B' := 12289 / 40,
        cert := { m := 614, r := 9 / 20, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (171 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 12), .pdd (46 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((1, 13), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 9), .pdd (73 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 10), .pdd (399 / 100) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((2, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 8), .pdd (153 / 20) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 9), .pdd (212 / 25) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((3, 10), .dmax { m := 662, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 7), .pdd (147 / 10) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 8), .pdd (83 / 5) { m := 682, r := 0, t := 1 } 341 0 0 1),
        ((4, 9), .dmax { m := 662, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 662, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_P_i9_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_P facsBase14
      B_tgt_fourteen_W_P (some B_mid3_fourteen_W_P) caps_14_w7_1 chain_14_P_i9_r9 = true := by
  decide +kernel

private def Wlo_14_P (iv : Fin 10) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | 1 => 11 / 8
  | 2 => 25 / 16
  | 3 => 7 / 4
  | 4 => 31 / 16
  | 5 => 17 / 8
  | 6 => 37 / 16
  | 7 => 5 / 2
  | 8 => 47 / 16
  | _ => 15 / 4

private def Whi_14_P (iv : Fin 10) : ℚ :=
  match iv.1 with
  | 0 => 11 / 8
  | 1 => 25 / 16
  | 2 => 7 / 4
  | 3 => 31 / 16
  | 4 => 17 / 8
  | 5 => 37 / 16
  | 6 => 5 / 2
  | 7 => 47 / 16
  | 8 => 15 / 4
  | _ => 7

private def capsOf_14_P (iv : Fin 10) : List ℚ :=
  match iv.1 with
  | 0 => caps_14_w11_8
  | 1 => caps_14_w25_16
  | 2 => caps_14_w7_4
  | 3 => caps_14_w31_16
  | 4 => caps_14_w17_8
  | 5 => caps_14_w37_16
  | 6 => caps_14_w5_2
  | 7 => caps_14_w47_16
  | 8 => caps_14_w15_4
  | _ => caps_14_w7_1

private def chainOf_14_P (iv : Fin 10) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | 0, 0 => chain_14_P_i0_r3
  | 0, 1 => chain_14_P_i0_r4
  | 0, 2 => chain_14_P_i0_r5
  | 0, 3 => chain_14_P_i0_r6
  | 0, 4 => chain_14_P_i0_r7
  | 0, 5 => chain_14_P_i0_r8
  | 0, _ => chain_14_P_i0_r9
  | 1, 0 => chain_14_P_i1_r3
  | 1, 1 => chain_14_P_i1_r4
  | 1, 2 => chain_14_P_i1_r5
  | 1, 3 => chain_14_P_i1_r6
  | 1, 4 => chain_14_P_i1_r7
  | 1, 5 => chain_14_P_i1_r8
  | 1, _ => chain_14_P_i1_r9
  | 2, 0 => chain_14_P_i2_r3
  | 2, 1 => chain_14_P_i2_r4
  | 2, 2 => chain_14_P_i2_r5
  | 2, 3 => chain_14_P_i2_r6
  | 2, 4 => chain_14_P_i2_r7
  | 2, 5 => chain_14_P_i2_r8
  | 2, _ => chain_14_P_i2_r9
  | 3, 0 => chain_14_P_i3_r3
  | 3, 1 => chain_14_P_i3_r4
  | 3, 2 => chain_14_P_i3_r5
  | 3, 3 => chain_14_P_i3_r6
  | 3, 4 => chain_14_P_i3_r7
  | 3, 5 => chain_14_P_i3_r8
  | 3, _ => chain_14_P_i3_r9
  | 4, 0 => chain_14_P_i4_r3
  | 4, 1 => chain_14_P_i4_r4
  | 4, 2 => chain_14_P_i4_r5
  | 4, 3 => chain_14_P_i4_r6
  | 4, 4 => chain_14_P_i4_r7
  | 4, 5 => chain_14_P_i4_r8
  | 4, _ => chain_14_P_i4_r9
  | 5, 0 => chain_14_P_i5_r3
  | 5, 1 => chain_14_P_i5_r4
  | 5, 2 => chain_14_P_i5_r5
  | 5, 3 => chain_14_P_i5_r6
  | 5, 4 => chain_14_P_i5_r7
  | 5, 5 => chain_14_P_i5_r8
  | 5, _ => chain_14_P_i5_r9
  | 6, 0 => chain_14_P_i6_r3
  | 6, 1 => chain_14_P_i6_r4
  | 6, 2 => chain_14_P_i6_r5
  | 6, 3 => chain_14_P_i6_r6
  | 6, 4 => chain_14_P_i6_r7
  | 6, 5 => chain_14_P_i6_r8
  | 6, _ => chain_14_P_i6_r9
  | 7, 0 => chain_14_P_i7_r3
  | 7, 1 => chain_14_P_i7_r4
  | 7, 2 => chain_14_P_i7_r5
  | 7, 3 => chain_14_P_i7_r6
  | 7, 4 => chain_14_P_i7_r7
  | 7, 5 => chain_14_P_i7_r8
  | 7, _ => chain_14_P_i7_r9
  | 8, 0 => chain_14_P_i8_r3
  | 8, 1 => chain_14_P_i8_r4
  | 8, 2 => chain_14_P_i8_r5
  | 8, 3 => chain_14_P_i8_r6
  | 8, 4 => chain_14_P_i8_r7
  | 8, 5 => chain_14_P_i8_r8
  | 8, _ => chain_14_P_i8_r9
  | _, 0 => chain_14_P_i9_r3
  | _, 1 => chain_14_P_i9_r4
  | _, 2 => chain_14_P_i9_r5
  | _, 3 => chain_14_P_i9_r6
  | _, 4 => chain_14_P_i9_r7
  | _, 5 => chain_14_P_i9_r8
  | _, _ => chain_14_P_i9_r9

private def ivList_14_P : List (Fin 10) := List.finRange 10

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = 14` (`k = 15`):**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_fourteen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 14, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fourteen_W_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 14 ((1 : ℝ) / (14 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_fourteen_W_P primes_fourteen_W_P
    331 0 0 1 modulus_fourteen_W_P primes_fourteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_P.toFinset, q) = NQ_fourteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_P_eq.symm)
  have hlog_ge : (B_tgt_fourteen_W_P : ℝ) ≤ Real.log ((360360 * NQ_fourteen_W_P : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v →
      360360 * NQ_fourteen_W_P ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 14) (M := 2048)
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
    by_cases h0 : w ≤ (11 / 8 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_14_P], by norm_num [Wlo_14_P]; linarith, by norm_num [Whi_14_P]; linarith⟩
    · push Not at h0
      by_cases h1 : w ≤ (25 / 16 : ℝ)
      · exact ⟨⟨1, by omega⟩, by simp [ivList_14_P], by norm_num [Wlo_14_P]; linarith, by norm_num [Whi_14_P]; linarith⟩
      · push Not at h1
        by_cases h2 : w ≤ (7 / 4 : ℝ)
        · exact ⟨⟨2, by omega⟩, by simp [ivList_14_P], by norm_num [Wlo_14_P]; linarith, by norm_num [Whi_14_P]; linarith⟩
        · push Not at h2
          by_cases h3 : w ≤ (31 / 16 : ℝ)
          · exact ⟨⟨3, by omega⟩, by simp [ivList_14_P], by norm_num [Wlo_14_P]; linarith, by norm_num [Whi_14_P]; linarith⟩
          · push Not at h3
            by_cases h4 : w ≤ (17 / 8 : ℝ)
            · exact ⟨⟨4, by omega⟩, by simp [ivList_14_P], by norm_num [Wlo_14_P]; linarith, by norm_num [Whi_14_P]; linarith⟩
            · push Not at h4
              by_cases h5 : w ≤ (37 / 16 : ℝ)
              · exact ⟨⟨5, by omega⟩, by simp [ivList_14_P], by norm_num [Wlo_14_P]; linarith, by norm_num [Whi_14_P]; linarith⟩
              · push Not at h5
                by_cases h6 : w ≤ (5 / 2 : ℝ)
                · exact ⟨⟨6, by omega⟩, by simp [ivList_14_P], by norm_num [Wlo_14_P]; linarith, by norm_num [Whi_14_P]; linarith⟩
                · push Not at h6
                  by_cases h7 : w ≤ (47 / 16 : ℝ)
                  · exact ⟨⟨7, by omega⟩, by simp [ivList_14_P], by norm_num [Wlo_14_P]; linarith, by norm_num [Whi_14_P]; linarith⟩
                  · push Not at h7
                    by_cases h8 : w ≤ (15 / 4 : ℝ)
                    · exact ⟨⟨8, by omega⟩, by simp [ivList_14_P], by norm_num [Wlo_14_P]; linarith, by norm_num [Whi_14_P]; linarith⟩
                    · push Not at h8
                      exact ⟨⟨9, by omega⟩, by simp [ivList_14_P], by norm_num [Wlo_14_P]; linarith, by norm_num [Whi_14_P]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk <;> interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
    have hδ : (3 : ℝ) ≤ rieszDelta 14 := by
      have h := LonelyRunner.rieszDelta_fourteen_ge; push_cast at h; linarith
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
        exact MultiRankShapeCert.schurW (by omega) (7063 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r3_w11_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨1, hiv⟩ ⟨1, hck⟩ = chain_14_P_i1_r4 from rfl]; dsimp only [chain_14_P_i1_r4]
        exact MultiRankShapeCert.schurW (by omega) (2609 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨1, hiv⟩ ⟨2, hck⟩ = chain_14_P_i1_r5 from rfl]; dsimp only [chain_14_P_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (1973 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨1, hiv⟩ ⟨3, hck⟩ = chain_14_P_i1_r6 from rfl]; dsimp only [chain_14_P_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨1, hiv⟩ ⟨4, hck⟩ = chain_14_P_i1_r7 from rfl]; dsimp only [chain_14_P_i1_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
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
    · interval_cases ck
      · rw [show chainOf_14_P ⟨2, hiv⟩ ⟨0, hck⟩ = chain_14_P_i2_r3 from rfl]; dsimp only [chain_14_P_i2_r3]
        exact MultiRankShapeCert.schurW (by omega) (40477 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r3_w25_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨2, hiv⟩ ⟨1, hck⟩ = chain_14_P_i2_r4 from rfl]; dsimp only [chain_14_P_i2_r4]
        exact MultiRankShapeCert.schurW (by omega) (2609 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨2, hiv⟩ ⟨2, hck⟩ = chain_14_P_i2_r5 from rfl]; dsimp only [chain_14_P_i2_r5]
        exact MultiRankShapeCert.schurW (by omega) (1973 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨2, hiv⟩ ⟨3, hck⟩ = chain_14_P_i2_r6 from rfl]; dsimp only [chain_14_P_i2_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨2, hiv⟩ ⟨4, hck⟩ = chain_14_P_i2_r7 from rfl]; dsimp only [chain_14_P_i2_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨2, hiv⟩ ⟨5, hck⟩ = chain_14_P_i2_r8 from rfl]; dsimp only [chain_14_P_i2_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨2, hiv⟩ ⟨6, hck⟩ = chain_14_P_i2_r9 from rfl]; dsimp only [chain_14_P_i2_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_14_P ⟨3, hiv⟩ ⟨0, hck⟩ = chain_14_P_i3_r3 from rfl]; dsimp only [chain_14_P_i3_r3]
        exact MultiRankShapeCert.schurW (by omega) (11451 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r3_w7_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨3, hiv⟩ ⟨1, hck⟩ = chain_14_P_i3_r4 from rfl]; dsimp only [chain_14_P_i3_r4]
        exact MultiRankShapeCert.schurW (by omega) (6936 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r4_w7_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨3, hiv⟩ ⟨2, hck⟩ = chain_14_P_i3_r5 from rfl]; dsimp only [chain_14_P_i3_r5]
        exact MultiRankShapeCert.schurW (by omega) (1973 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨3, hiv⟩ ⟨3, hck⟩ = chain_14_P_i3_r6 from rfl]; dsimp only [chain_14_P_i3_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨3, hiv⟩ ⟨4, hck⟩ = chain_14_P_i3_r7 from rfl]; dsimp only [chain_14_P_i3_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨3, hiv⟩ ⟨5, hck⟩ = chain_14_P_i3_r8 from rfl]; dsimp only [chain_14_P_i3_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨3, hiv⟩ ⟨6, hck⟩ = chain_14_P_i3_r9 from rfl]; dsimp only [chain_14_P_i3_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_14_P ⟨4, hiv⟩ ⟨0, hck⟩ = chain_14_P_i4_r3 from rfl]; dsimp only [chain_14_P_i4_r3]
        exact MultiRankShapeCert.schurW (by omega) (51277 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r3_w31_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨4, hiv⟩ ⟨1, hck⟩ = chain_14_P_i4_r4 from rfl]; dsimp only [chain_14_P_i4_r4]
        exact MultiRankShapeCert.schurW (by omega) (31059 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r4_w31_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨4, hiv⟩ ⟨2, hck⟩ = chain_14_P_i4_r5 from rfl]; dsimp only [chain_14_P_i4_r5]
        exact MultiRankShapeCert.schurW (by omega) (1973 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨4, hiv⟩ ⟨3, hck⟩ = chain_14_P_i4_r6 from rfl]; dsimp only [chain_14_P_i4_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨4, hiv⟩ ⟨4, hck⟩ = chain_14_P_i4_r7 from rfl]; dsimp only [chain_14_P_i4_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨4, hiv⟩ ⟨5, hck⟩ = chain_14_P_i4_r8 from rfl]; dsimp only [chain_14_P_i4_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨4, hiv⟩ ⟨6, hck⟩ = chain_14_P_i4_r9 from rfl]; dsimp only [chain_14_P_i4_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_14_P ⟨5, hiv⟩ ⟨0, hck⟩ = chain_14_P_i5_r3 from rfl]; dsimp only [chain_14_P_i5_r3]
        exact MultiRankShapeCert.directW (by omega) (3002 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r3_w17_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨5, hiv⟩ ⟨1, hck⟩ = chain_14_P_i5_r4 from rfl]; dsimp only [chain_14_P_i5_r4]
        exact MultiRankShapeCert.schurW (by omega) (34447 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r4_w17_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨5, hiv⟩ ⟨2, hck⟩ = chain_14_P_i5_r5 from rfl]; dsimp only [chain_14_P_i5_r5]
        exact MultiRankShapeCert.schurW (by omega) (4173 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r5_w17_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨5, hiv⟩ ⟨3, hck⟩ = chain_14_P_i5_r6 from rfl]; dsimp only [chain_14_P_i5_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨5, hiv⟩ ⟨4, hck⟩ = chain_14_P_i5_r7 from rfl]; dsimp only [chain_14_P_i5_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨5, hiv⟩ ⟨5, hck⟩ = chain_14_P_i5_r8 from rfl]; dsimp only [chain_14_P_i5_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨5, hiv⟩ ⟨6, hck⟩ = chain_14_P_i5_r9 from rfl]; dsimp only [chain_14_P_i5_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_14_P ⟨6, hiv⟩ ⟨0, hck⟩ = chain_14_P_i6_r3 from rfl]; dsimp only [chain_14_P_i6_r3]
        exact MultiRankShapeCert.directW (by omega) (70497 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r3_w37_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨6, hiv⟩ ⟨1, hck⟩ = chain_14_P_i6_r4 from rfl]; dsimp only [chain_14_P_i6_r4]
        exact MultiRankShapeCert.schurW (by omega) (9474 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r4_w37_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨6, hiv⟩ ⟨2, hck⟩ = chain_14_P_i6_r5 from rfl]; dsimp only [chain_14_P_i6_r5]
        exact MultiRankShapeCert.schurW (by omega) (11477 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r5_w37_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨6, hiv⟩ ⟨3, hck⟩ = chain_14_P_i6_r6 from rfl]; dsimp only [chain_14_P_i6_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨6, hiv⟩ ⟨4, hck⟩ = chain_14_P_i6_r7 from rfl]; dsimp only [chain_14_P_i6_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨6, hiv⟩ ⟨5, hck⟩ = chain_14_P_i6_r8 from rfl]; dsimp only [chain_14_P_i6_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨6, hiv⟩ ⟨6, hck⟩ = chain_14_P_i6_r9 from rfl]; dsimp only [chain_14_P_i6_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_14_P ⟨7, hiv⟩ ⟨0, hck⟩ = chain_14_P_i7_r3 from rfl]; dsimp only [chain_14_P_i7_r3]
        exact MultiRankShapeCert.directW (by omega) (20559 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r3_w5_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨7, hiv⟩ ⟨1, hck⟩ = chain_14_P_i7_r4 from rfl]; dsimp only [chain_14_P_i7_r4]
        exact MultiRankShapeCert.directW (by omega) (41133 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r4_w5_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨7, hiv⟩ ⟨2, hck⟩ = chain_14_P_i7_r5 from rfl]; dsimp only [chain_14_P_i7_r5]
        exact MultiRankShapeCert.schurW (by omega) (4873 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r5_w39_16 u' hu0 hu (le_trans (by push_cast; norm_num : ((39 / 16 : ℚ) : ℝ) ≤ ((5 / 2 : ℚ) : ℝ)) hW)
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨7, hiv⟩ ⟨3, hck⟩ = chain_14_P_i7_r6 from rfl]; dsimp only [chain_14_P_i7_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨7, hiv⟩ ⟨4, hck⟩ = chain_14_P_i7_r7 from rfl]; dsimp only [chain_14_P_i7_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨7, hiv⟩ ⟨5, hck⟩ = chain_14_P_i7_r8 from rfl]; dsimp only [chain_14_P_i7_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨7, hiv⟩ ⟨6, hck⟩ = chain_14_P_i7_r9 from rfl]; dsimp only [chain_14_P_i7_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_14_P ⟨8, hiv⟩ ⟨0, hck⟩ = chain_14_P_i8_r3 from rfl]; dsimp only [chain_14_P_i8_r3]
        exact MultiRankShapeCert.directW (by omega) (5769 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r3_w47_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨8, hiv⟩ ⟨1, hck⟩ = chain_14_P_i8_r4 from rfl]; dsimp only [chain_14_P_i8_r4]
        exact MultiRankShapeCert.directW (by omega) (14428 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r4_w47_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨8, hiv⟩ ⟨2, hck⟩ = chain_14_P_i8_r5 from rfl]; dsimp only [chain_14_P_i8_r5]
        exact MultiRankShapeCert.directW (by omega) (28867 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r5_w47_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨8, hiv⟩ ⟨3, hck⟩ = chain_14_P_i8_r6 from rfl]; dsimp only [chain_14_P_i8_r6]
        exact MultiRankShapeCert.directW (by omega) (16213 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r6_w47_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨8, hiv⟩ ⟨4, hck⟩ = chain_14_P_i8_r7 from rfl]; dsimp only [chain_14_P_i8_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨8, hiv⟩ ⟨5, hck⟩ = chain_14_P_i8_r8 from rfl]; dsimp only [chain_14_P_i8_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨8, hiv⟩ ⟨6, hck⟩ = chain_14_P_i8_r9 from rfl]; dsimp only [chain_14_P_i8_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_14_P ⟨9, hiv⟩ ⟨0, hck⟩ = chain_14_P_i9_r3 from rfl]; dsimp only [chain_14_P_i9_r3]
        exact MultiRankShapeCert.directW (by omega) (40953 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r3_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨9, hiv⟩ ⟨1, hck⟩ = chain_14_P_i9_r4 from rfl]; dsimp only [chain_14_P_i9_r4]
        exact MultiRankShapeCert.directW (by omega) (5121 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r4_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨9, hiv⟩ ⟨2, hck⟩ = chain_14_P_i9_r5 from rfl]; dsimp only [chain_14_P_i9_r5]
        exact MultiRankShapeCert.directW (by omega) (5123 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r5_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨9, hiv⟩ ⟨3, hck⟩ = chain_14_P_i9_r6 from rfl]; dsimp only [chain_14_P_i9_r6]
        exact MultiRankShapeCert.directW (by omega) (6406 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r6_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨9, hiv⟩ ⟨4, hck⟩ = chain_14_P_i9_r7 from rfl]; dsimp only [chain_14_P_i9_r7]
        exact MultiRankShapeCert.directW (by omega) (12817 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r7_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨9, hiv⟩ ⟨5, hck⟩ = chain_14_P_i9_r8 from rfl]; dsimp only [chain_14_P_i9_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_P ⟨9, hiv⟩ ⟨6, hck⟩ = chain_14_P_i9_r9 from rfl]; dsimp only [chain_14_P_i9_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w11_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_P, caps_14_w11_8] using hRle) (by simpa [capsOf_14_P, caps_14_w11_8] using hcap_ne) s hs
      simpa [Whi_14_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w25_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_P, caps_14_w25_16] using hRle) (by simpa [capsOf_14_P, caps_14_w25_16] using hcap_ne) s hs
      simpa [Whi_14_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w7_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_P, caps_14_w7_4] using hRle) (by simpa [capsOf_14_P, caps_14_w7_4] using hcap_ne) s hs
      simpa [Whi_14_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w31_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_P, caps_14_w31_16] using hRle) (by simpa [capsOf_14_P, caps_14_w31_16] using hcap_ne) s hs
      simpa [Whi_14_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w17_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_P, caps_14_w17_8] using hRle) (by simpa [capsOf_14_P, caps_14_w17_8] using hcap_ne) s hs
      simpa [Whi_14_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w37_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_P, caps_14_w37_16] using hRle) (by simpa [capsOf_14_P, caps_14_w37_16] using hcap_ne) s hs
      simpa [Whi_14_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w5_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_P, caps_14_w5_2] using hRle) (by simpa [capsOf_14_P, caps_14_w5_2] using hcap_ne) s hs
      simpa [Whi_14_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w47_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_P, caps_14_w47_16] using hRle) (by simpa [capsOf_14_P, caps_14_w47_16] using hcap_ne) s hs
      simpa [Whi_14_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w15_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_P, caps_14_w15_4] using hRle) (by simpa [capsOf_14_P, caps_14_w15_4] using hcap_ne) s hs
      simpa [Whi_14_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w7_1_ok j hj1 hjle R hR0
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
    · interval_cases ck
      · exact chain_14_P_i2_r3_ok
      · exact chain_14_P_i2_r4_ok
      · exact chain_14_P_i2_r5_ok
      · exact chain_14_P_i2_r6_ok
      · exact chain_14_P_i2_r7_ok
      · exact chain_14_P_i2_r8_ok
      · exact chain_14_P_i2_r9_ok
    · interval_cases ck
      · exact chain_14_P_i3_r3_ok
      · exact chain_14_P_i3_r4_ok
      · exact chain_14_P_i3_r5_ok
      · exact chain_14_P_i3_r6_ok
      · exact chain_14_P_i3_r7_ok
      · exact chain_14_P_i3_r8_ok
      · exact chain_14_P_i3_r9_ok
    · interval_cases ck
      · exact chain_14_P_i4_r3_ok
      · exact chain_14_P_i4_r4_ok
      · exact chain_14_P_i4_r5_ok
      · exact chain_14_P_i4_r6_ok
      · exact chain_14_P_i4_r7_ok
      · exact chain_14_P_i4_r8_ok
      · exact chain_14_P_i4_r9_ok
    · interval_cases ck
      · exact chain_14_P_i5_r3_ok
      · exact chain_14_P_i5_r4_ok
      · exact chain_14_P_i5_r5_ok
      · exact chain_14_P_i5_r6_ok
      · exact chain_14_P_i5_r7_ok
      · exact chain_14_P_i5_r8_ok
      · exact chain_14_P_i5_r9_ok
    · interval_cases ck
      · exact chain_14_P_i6_r3_ok
      · exact chain_14_P_i6_r4_ok
      · exact chain_14_P_i6_r5_ok
      · exact chain_14_P_i6_r6_ok
      · exact chain_14_P_i6_r7_ok
      · exact chain_14_P_i6_r8_ok
      · exact chain_14_P_i6_r9_ok
    · interval_cases ck
      · exact chain_14_P_i7_r3_ok
      · exact chain_14_P_i7_r4_ok
      · exact chain_14_P_i7_r5_ok
      · exact chain_14_P_i7_r6_ok
      · exact chain_14_P_i7_r7_ok
      · exact chain_14_P_i7_r8_ok
      · exact chain_14_P_i7_r9_ok
    · interval_cases ck
      · exact chain_14_P_i8_r3_ok
      · exact chain_14_P_i8_r4_ok
      · exact chain_14_P_i8_r5_ok
      · exact chain_14_P_i8_r6_ok
      · exact chain_14_P_i8_r7_ok
      · exact chain_14_P_i8_r8_ok
      · exact chain_14_P_i8_r9_ok
    · interval_cases ck
      · exact chain_14_P_i9_r3_ok
      · exact chain_14_P_i9_r4_ok
      · exact chain_14_P_i9_r5_ok
      · exact chain_14_P_i9_r6_ok
      · exact chain_14_P_i9_r7_ok
      · exact chain_14_P_i9_r8_ok
      · exact chain_14_P_i9_r9_ok

/-! ## §4  Track `G` (`GenumCaps.HasRelationCellCaps 14 GenumCapsLow.genumCaps14`, `55` primes, `B_tgt = 329.5000`) -/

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
    have h := LonelyRunner.rieszDelta_fourteen_ge; push_cast at h; linarith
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

def B_tgt_fourteen_W_G : ℚ := 659 / 2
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
      330 0 0 1 modulus_fourteen_W_G = true := by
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
        Rs := [9 / 1000, 17 / 1000, 31 / 1000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 1 / 10, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [3239 / 10000000, 8319 / 10000000, 12969 / 5000000, 4323 / 1250000, 46113 / 10000000, 12297 / 2000000, 4099 / 500000, 109307 / 10000000, 145743 / 10000000, 48581 / 2500000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 18641 / 50,
        cert := { m := 745, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 734, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 734, r := 0, t := 1 }),
        ((4, 7), .pdd (2470) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((4, 8), .pdd (1260) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((4, 9), .dmax { m := 734, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((5, 6), .pdd (12900) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((5, 7), .pdd (5000) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((5, 8), .pdd (2550) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((5, 9), .dmax { m := 734, r := 0, t := 1 }),
        ((6, 5), .pdd (103000) { m := 753, r := 0, t := 1 } 377 1 2 10),
        ((6, 6), .pdd (24400) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((6, 7), .pdd (9430) { m := 753, r := 0, t := 1 } 377 0 0 1),
        ((6, 8), .pdd (4800) { m := 753, r := 0, t := 1 } 377 0 0 1),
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
        Rs := [23 / 2000, 17 / 1000, 73 / 2000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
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
        Rs := [23 / 2000, 37 / 2000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [33 / 62500, 839 / 1000000, 517 / 200000, 3447 / 1000000, 1149 / 250000, 6129 / 1000000, 2043 / 250000, 681 / 62500, 14529 / 1000000, 19373 / 1000000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 9238 / 25,
        cert := { m := 739, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 734, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 8), .pdd (355) { m := 742, r := 0, t := 1 } 372 1 5 10),
        ((3, 9), .pdd (228) { m := 742, r := 0, t := 1 } 372 0 0 1),
        ((3, 10), .dmax { m := 734, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 734, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 80967000000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 41 / 2000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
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
        Rs := [23 / 2000, 9 / 400, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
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
    330 0 0 1 modulus_fourteen_W_G primes_fourteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_G.toFinset, q) = NQ_fourteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_G_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 14) (M := 2048)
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
      simpa [chain_14_G_m0_r0, caps_14_w7_1] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w7_1_ok j hj1 hjle R hR0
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
        Rs := [17 / 2000, 17 / 1000, 4 / 125, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 221 / 2000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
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
        ((4, 7), .pdd (528) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((4, 8), .pdd (333) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((4, 9), .dmax { m := 732, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 732, r := 0, t := 1 }),
        ((5, 6), .pdd (2060) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((5, 7), .pdd (1070) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((5, 8), .pdd (672) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((5, 9), .dmax { m := 732, r := 0, t := 1 }),
        ((6, 5), .pdd (10600) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((6, 6), .pdd (3890) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((6, 7), .pdd (2010) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((6, 8), .pdd (1270) { m := 734, r := 0, t := 1 } 367 0 0 1),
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
        Rs := [11 / 1000, 17 / 1000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
        ds := [4839 / 10000000, 6719 / 10000000, 12969 / 5000000, 4323 / 1250000, 46113 / 10000000, 12297 / 2000000, 4099 / 500000, 109307 / 10000000, 145743 / 10000000, 48581 / 2500000, 63327 / 1000000, 29997 / 200000, 23331 / 50000],
        B' := 37151 / 100,
        cert := { m := 743, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 12), .dmax { m := 732, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 732, r := 0, t := 1 }),
        ((3, 8), .pdd (178) { m := 734, r := 0, t := 1 } 367 0 0 1),
        ((3, 9), .pdd (124) { m := 734, r := 0, t := 1 } 367 0 0 1),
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
        Rs := [23 / 2000, 7 / 400, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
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
        Rs := [23 / 2000, 9 / 500, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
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
        Rs := [23 / 2000, 19 / 1000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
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
        Rs := [23 / 2000, 1 / 50, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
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
        Rs := [23 / 2000, 21 / 1000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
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
        Rs := [23 / 2000, 11 / 500, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 2 / 15, 11 / 60, 4 / 15, 13 / 30],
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
        Rs := [23 / 2000, 9 / 400, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000, 267 / 2000, 11 / 60, 4 / 15, 13 / 30],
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
    330 0 0 1 modulus_fourteen_W_G primes_fourteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_G.toFinset, q) = NQ_fourteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_G_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 14) (M := 2048)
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
      simpa [chain_14_G_m1_r0, caps_14_w7_1] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w7_1_ok j hj1 hjle R hR0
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
        Rs := [7 / 1000, 17 / 1000, 31 / 1000, 6 / 125, 253 / 4000, 9 / 125, 377 / 4000, 47 / 500, 259 / 2000],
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
        ((5, 6), .pdd (1230) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 7), .pdd (690) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 8), .pdd (460) { m := 732, r := 0, t := 1 } 366 0 0 1),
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
        Rs := [1 / 100, 47 / 2000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000],
        ds := [3999 / 10000000, 2261 / 1250000, 16479 / 5000000, 8789 / 2000000, 59297 / 10000000, 79063 / 10000000, 52709 / 5000000, 70279 / 5000000, 187411 / 10000000],
        B' := 8549 / 25,
        cert := { m := 683, r := 23 / 25, t := 8 }
      },
      closures := [
        ((1, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 10), .pdd (287 / 10) { m := 720, r := 0, t := 1 } 361 1 7 10),
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 8), .pdd (949 / 10) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((3, 9), .pdd (371 / 5) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((3, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 7), .pdd (301) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((4, 8), .pdd (206) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((4, 9), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((6, 5), .pdd (4510) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((6, 6), .pdd (1970) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((6, 7), .pdd (1150) { m := 720, r := 0, t := 1 } 361 0 0 1),
        ((6, 8), .pdd (787) { m := 720, r := 0, t := 1 } 361 0 0 1),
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
        Rs := [7 / 1000, 17 / 1000, 31 / 1000, 199 / 4000, 253 / 4000, 37 / 500, 377 / 4000, 97 / 1000],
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
        ((4, 7), .pdd (367) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 8), .pdd (262) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 9), .pdd (205) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((5, 6), .pdd (1310) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 7), .pdd (743) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 8), .pdd (529) { m := 732, r := 0, t := 1 } 366 0 0 1),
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000, 7771 / 500000],
        B' := 16521 / 50,
        cert := { m := 660, r := 21 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 9), .pdd (193 / 10) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((2, 10), .pdd (88 / 5) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 8), .pdd (511 / 10) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((3, 9), .pdd (224 / 5) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((3, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((6, 5), .pdd (1300) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((6, 6), .pdd (728) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((6, 7), .pdd (512) { m := 706, r := 0, t := 1 } 354 0 0 1),
        ((6, 8), .pdd (424) { m := 706, r := 0, t := 1 } 354 0 0 1),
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
        Rs := [17 / 2000, 9 / 400, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500],
        ds := [2889 / 10000000, 8679 / 5000000, 33747 / 10000000, 11249 / 2500000, 61013 / 10000000, 83329 / 10000000],
        B' := 7849 / 25,
        cert := { m := 627, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 10), .pdd (507 / 10) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 8), .pdd (182) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 9), .pdd (136) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((3, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 7), .pdd (587) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 8), .pdd (395) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((4, 9), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((5, 6), .pdd (2110) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 7), .pdd (1190) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 8), .pdd (798) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((5, 9), .dmax { m := 702, r := 0, t := 1 }),
        ((6, 5), .pdd (9720) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 6), .pdd (3980) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 7), .pdd (2240) { m := 732, r := 0, t := 1 } 366 0 0 1),
        ((6, 8), .pdd (1510) { m := 732, r := 0, t := 1 } 366 0 0 1)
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000],
        B' := 6023 / 20,
        cert := { m := 602, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 9), .pdd (45 / 2) { m := 705, r := 0, t := 1 } 353 0 0 1),
        ((2, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 8), .pdd (607 / 10) { m := 705, r := 0, t := 1 } 353 0 0 1),
        ((3, 9), .pdd (261 / 5) { m := 705, r := 0, t := 1 } 353 0 0 1),
        ((3, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 7), .pdd (163) { m := 705, r := 0, t := 1 } 353 0 0 1),
        ((4, 8), .pdd (132) { m := 705, r := 0, t := 1 } 353 0 0 1),
        ((4, 9), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((5, 6), .pdd (451) { m := 705, r := 0, t := 1 } 353 0 0 1),
        ((5, 7), .pdd (330) { m := 705, r := 0, t := 1 } 353 0 0 1),
        ((5, 8), .pdd (267) { m := 705, r := 0, t := 1 } 353 0 0 1),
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000],
        B' := 6161 / 20,
        cert := { m := 616, r := 1 / 10, t := 2 }
      },
      closures := [
        ((1, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 9), .pdd (23) { m := 704, r := 0, t := 1 } 353 0 0 1),
        ((2, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 8), .pdd (623 / 10) { m := 704, r := 0, t := 1 } 353 0 0 1),
        ((3, 9), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 702, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 702, r := 0, t := 1 }),
        ((4, 7), .pdd (168) { m := 704, r := 0, t := 1 } 353 0 0 1),
        ((4, 8), .pdd (135) { m := 704, r := 0, t := 1 } 353 0 0 1),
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
    330 0 0 1 modulus_fourteen_W_G primes_fourteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_G.toFinset, q) = NQ_fourteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_G_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 14) (M := 2048)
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
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w7_1_ok j hj1 hjle R hR0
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
        Rs := [1 / 210, 31 / 2000, 31 / 1000, 47 / 1000, 253 / 4000, 147 / 2000, 377 / 4000, 199 / 2000, 259 / 2000],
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
        ((5, 6), .pdd (306 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 7), .pdd (55) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 8), .pdd (259 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 9), .pdd (517 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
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
        Rs := [7 / 1000, 47 / 2000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000],
        ds := [1959 / 10000000, 20127 / 10000000, 16479 / 5000000, 8789 / 2000000, 59297 / 10000000, 79063 / 10000000, 52709 / 5000000, 70279 / 5000000, 187411 / 10000000],
        B' := 34621 / 100,
        cert := { m := 692, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 10), .pdd (999 / 100) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 11), .pdd (989 / 100) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 8), .pdd (124 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 9), .pdd (114 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 10), .pdd (111 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 7), .pdd (318 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 8), .pdd (539 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 9), .pdd (247 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((6, 5), .pdd (462) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 6), .pdd (311) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 7), .pdd (243) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 8), .pdd (206) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 4), .pdd (2690) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 5), .pdd (1320) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 6), .pdd (888) { m := 702, r := 0, t := 1 } 351 0 0 1)
      ]
    },
    {
      lamPrev := 786870000000000000000000,
      nextRow := {
        Rs := [21 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200],
        ds := [4409 / 10000000, 20587 / 10000000, 30499 / 10000000, 8699 / 2000000, 61013 / 10000000, 83329 / 10000000, 111951 / 10000000, 155421 / 10000000, 109109 / 5000000],
        B' := 33823 / 100,
        cert := { m := 676, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (207 / 50) { m := 692, r := 0, t := 1 } 347 2 39 100),
        ((1, 13), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 9), .pdd (51 / 5) { m := 692, r := 0, t := 1 } 347 0 0 1),
        ((2, 10), .pdd (999 / 100) { m := 692, r := 0, t := 1 } 347 0 0 1),
        ((2, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((9, 3), .pdd (14800) { m := 692, r := 0, t := 1 } 347 0 0 1),
        ((9, 4), .pdd (3730) { m := 692, r := 0, t := 1 } 347 0 0 1),
        ((9, 5), .pdd (1950) { m := 692, r := 0, t := 1 } 347 0 0 1)
      ]
    },
    {
      lamPrev := 251690000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000, 7771 / 500000, 21821 / 1000000],
        B' := 16823 / 50,
        cert := { m := 672, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (233 / 100) { m := 676, r := 0, t := 1 } 339 0 0 1),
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
        Rs := [1 / 210, 17 / 1000, 17 / 500, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000],
        ds := [453 / 5000000, 10651 / 10000000, 8669 / 2500000, 23841 / 5000000, 7947 / 1250000, 2649 / 312500, 883 / 78125, 155421 / 10000000],
        B' := 8626 / 25,
        cert := { m := 690, r := 2 / 25, t := 2 }
      },
      closures := [
        ((2, 11), .pdd (477 / 50) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 8), .pdd (91 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 9), .pdd (91 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 10), .pdd (183 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 7), .pdd (184 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 8), .pdd (36) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 9), .pdd (359 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((5, 6), .pdd (423 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 7), .pdd (372 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 8), .pdd (727 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 9), .pdd (145 / 2) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 5), .pdd (208) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 6), .pdd (160) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 7), .pdd (140) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 8), .pdd (137) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 5), .pdd (366) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 6), .pdd (282) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((7, 7), .pdd (248) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 4), .pdd (990) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 5), .pdd (593) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((8, 6), .pdd (456) { m := 702, r := 0, t := 1 } 351 0 0 1)
      ]
    },
    {
      lamPrev := 503500000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000, 7771 / 500000],
        B' := 16521 / 50,
        cert := { m := 660, r := 21 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 9), .pdd (991 / 100) { m := 690, r := 0, t := 1 } 346 0 0 1),
        ((2, 10), .pdd (971 / 100) { m := 690, r := 0, t := 1 } 346 0 0 1),
        ((2, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 8), .pdd (239 / 10) { m := 690, r := 0, t := 1 } 346 0 0 1),
        ((3, 9), .pdd (23) { m := 690, r := 0, t := 1 } 346 0 0 1),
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000],
        B' := 32041 / 100,
        cert := { m := 640, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (177 / 50) { m := 686, r := 0, t := 1 } 344 1 9 10),
        ((1, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 9), .pdd (903 / 100) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((2, 10), .pdd (447 / 50) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((2, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 8), .pdd (107 / 5) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((3, 9), .pdd (21) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((3, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 7), .pdd (243 / 5) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((4, 8), .pdd (233 / 5) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((4, 9), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((5, 6), .pdd (106) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((5, 7), .pdd (491 / 5) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((5, 8), .pdd (471 / 5) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((5, 9), .dmax { m := 674, r := 0, t := 1 }),
        ((6, 5), .pdd (231) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((6, 6), .pdd (200) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((6, 7), .pdd (185) { m := 686, r := 0, t := 1 } 344 0 0 1),
        ((6, 8), .pdd (178) { m := 686, r := 0, t := 1 } 344 0 0 1),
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
        Rs := [7 / 1000, 47 / 2000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500],
        ds := [1959 / 10000000, 20127 / 10000000, 16479 / 5000000, 8789 / 2000000, 61013 / 10000000, 83329 / 10000000],
        B' := 15799 / 50,
        cert := { m := 631, r := 24 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 10), .pdd (987 / 100) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 11), .pdd (489 / 50) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 8), .pdd (117 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 9), .pdd (45 / 2) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 10), .pdd (22) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 7), .pdd (273 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 8), .pdd (509 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 9), .pdd (244 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((5, 6), .pdd (125) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 7), .pdd (110) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 8), .pdd (103) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 9), .dmax { m := 674, r := 0, t := 1 }),
        ((6, 5), .pdd (297) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 6), .pdd (236) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 7), .pdd (209) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((6, 8), .pdd (194) { m := 702, r := 0, t := 1 } 351 0 0 1)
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
        Rs := [21 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000],
        ds := [4409 / 10000000, 20587 / 10000000, 30499 / 10000000, 8699 / 2000000, 61013 / 10000000],
        B' := 3021 / 10,
        cert := { m := 604, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 9), .pdd (92 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 10), .pdd (169 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 8), .pdd (483 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 9), .pdd (214 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 7), .pdd (125) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 8), .pdd (105) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 9), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((5, 6), .pdd (330) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 7), .pdd (253) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((5, 8), .pdd (212) { m := 702, r := 0, t := 1 } 351 0 0 1),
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000],
        B' := 6161 / 20,
        cert := { m := 616, r := 1 / 10, t := 2 }
      },
      closures := [
        ((1, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 9), .pdd (101 / 5) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 10), .pdd (183 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((2, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 8), .pdd (537 / 10) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 9), .pdd (47) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((3, 10), .dmax { m := 674, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 674, r := 0, t := 1 }),
        ((4, 7), .pdd (141) { m := 702, r := 0, t := 1 } 351 0 0 1),
        ((4, 8), .pdd (117) { m := 702, r := 0, t := 1 } 351 0 0 1),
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
    330 0 0 1 modulus_fourteen_W_G primes_fourteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_G.toFinset, q) = NQ_fourteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_G_eq.symm)
  have hdvd : 360360 * NQ_fourteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 14) (M := 2048)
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
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w7_1_ok j hj1 hjle R hR0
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

def caps_14_w27_16_pairs : List (ℕ × ℕ) :=
  [(1, 80), (1, 40), (149, 4000), (51, 1000), (133, 2000), (167, 2000), (409, 4000), (99, 800), (593, 4000), (711, 4000), (429, 2000), (33, 125), (0, 1)]
def caps_14_w27_16 : List ℚ := ratCapsToList caps_14_w27_16_pairs
theorem caps_14_w27_16_ok : checkRatCapsNatDyadic 14 2048 27 16 caps_14_w27_16_pairs = true := by
  decide +kernel

def chain_14_G_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 4586400 / 2609,
  Dcell := 585,
  W_lo := 1 / 2,
  W_hi := 27 / 16,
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
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 210, 33 / 2000, 31 / 1000, 101 / 2000, 133 / 2000, 41 / 500, 47 / 500, 229 / 2000, 259 / 2000],
        ds := [453 / 5000000, 9981 / 10000000, 27547 / 10000000, 45633 / 10000000, 15211 / 2500000, 40563 / 5000000, 108169 / 10000000, 72113 / 5000000, 96151 / 5000000],
        B' := 35661 / 100,
        cert := { m := 713, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (47 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .pdd (111 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (131 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (143 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (183 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (23 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (144 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 6), .pdd (79 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (541 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (173 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (87 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (183 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (64 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 51 / 1000, 133 / 2000, 167 / 2000, 409 / 4000, 99 / 800, 593 / 4000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 12133 / 2500000, 36421 / 5000000, 101989 / 10000000, 69649 / 5000000, 9717 / 500000, 266533 / 10000000],
        B' := 67043 / 200,
        cert := { m := 670, r := 43 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (259 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (291 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (467 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (21 / 4) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (601 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (221 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (979 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (11) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((6, 5), .pdd (114 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (267 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (303 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (67 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (313 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (38) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (89 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (101 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (48) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (291 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (341 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 3), .pdd (559 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (679 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (412 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 163540000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 51 / 1000, 133 / 2000, 167 / 2000, 409 / 4000, 99 / 800, 593 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4853 / 1000000, 1821 / 250000, 5099 / 500000, 13929 / 1000000, 9717 / 500000, 26653 / 1000000],
        B' := 65709 / 200,
        cert := { m := 657, r := 9 / 100, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (191 / 100) { m := 670, r := 0, t := 1 } 336 0 0 1),
        ((1, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i0_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w27_16 chain_14_G_i0_r4 = true := by
  decide +kernel

def chain_14_G_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 1973,
  Dcell := 7605,
  W_lo := 1 / 2,
  W_hi := 27 / 16,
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
        ((3, 11), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [1 / 210, 39 / 2000, 149 / 4000, 51 / 1000, 133 / 2000, 167 / 2000, 409 / 4000, 99 / 800],
        ds := [453 / 5000000, 14301 / 10000000, 7613 / 2000000, 25377 / 5000000, 36421 / 5000000, 101989 / 10000000, 69649 / 5000000, 9717 / 500000],
        B' := 67323 / 200,
        cert := { m := 673, r := 23 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (101 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (66 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (79 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (423 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (111 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (691 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (154 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (203 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (53 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (66 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (393 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (11) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (29 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (19) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (207 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (131 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (183 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (121 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (127 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (201 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (281 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 151070000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 51 / 1000, 133 / 2000, 167 / 2000, 409 / 4000, 99 / 800],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4853 / 1000000, 1821 / 250000, 5099 / 500000, 13929 / 1000000, 9717 / 500000],
        B' := 8077 / 25,
        cert := { m := 646, r := 4 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (11 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (529 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i0_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w27_16 chain_14_G_i0_r5 = true := by
  decide +kernel

def chain_14_G_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 1 / 2,
  W_hi := 27 / 16,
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
        ((2, 12), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (253 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (159 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 51 / 1000, 133 / 2000, 167 / 2000, 409 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4853 / 1000000, 1821 / 250000, 5099 / 500000, 13929 / 1000000],
        B' := 15773 / 50,
        cert := { m := 630, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (213 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (56 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (127 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (52 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (111 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (203 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (109 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (357 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (194 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (419 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((6, 5), .pdd (579 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (637 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (347 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (374 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (971 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (193 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (106) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (116) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i0_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w27_16 chain_14_G_i0_r6 = true := by
  decide +kernel

def chain_14_G_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 1 / 2,
  W_hi := 27 / 16,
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
        Rs := [1 / 210, 47 / 2000, 149 / 4000, 51 / 1000, 133 / 2000, 167 / 2000],
        ds := [453 / 5000000, 1059 / 500000, 33409 / 10000000, 12133 / 2500000, 36421 / 5000000, 101989 / 10000000],
        B' := 31757 / 100,
        cert := { m := 635, r := 7 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (11 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (63 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (173 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (209 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (489 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (23 / 4) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (363 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (877 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (821 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (11) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (139 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (84 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (993 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (147 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (197 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (249 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i0_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w27_16 chain_14_G_i0_r7 = true := by
  decide +kernel

def chain_14_G_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 1 / 2,
  W_hi := 27 / 16,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 51 / 1000, 133 / 2000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4853 / 1000000, 1821 / 250000],
        B' := 59827 / 200,
        cert := { m := 598, r := 27 / 100, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (9 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (343 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (143 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (797 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (66 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (15) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (167 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (108 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (253 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (144 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i0_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w27_16 chain_14_G_i0_r8 = true := by
  decide +kernel

def chain_14_G_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 1 / 2,
  W_hi := 27 / 16,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 51 / 1000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4853 / 1000000],
        B' := 12291 / 40,
        cert := { m := 614, r := 11 / 20, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (193 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (41 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (159 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (219 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (149 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (167 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (92 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i0_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w27_16 chain_14_G_i0_r9 = true := by
  decide +kernel

def caps_14_w15_8_pairs : List (ℕ × ℕ) :=
  [(1, 80), (1, 40), (149, 4000), (203, 4000), (33, 500), (331, 4000), (203, 2000), (49, 400), (147, 1000), (141, 800), (851, 4000), (1047, 4000), (0, 1)]
def caps_14_w15_8 : List ℚ := ratCapsToList caps_14_w15_8_pairs
theorem caps_14_w15_8_ok : checkRatCapsNatDyadic 14 2048 15 8 caps_14_w15_8_pairs = true := by
  decide +kernel

def chain_14_G_i1_r4 : WIntervalChainRat := {
  r := 4,
  X := 2548000 / 1481,
  Dcell := 585,
  W_lo := 27 / 16,
  W_hi := 15 / 8,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 40473 / 100,
    cert := { m := 809, r := 23 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 21 / 1000, 31 / 1000, 23 / 500, 57 / 1000, 141 / 2000, 9 / 100, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 1343 / 1000000, 20797 / 10000000, 18747 / 5000000, 6249 / 1250000, 66657 / 10000000, 22219 / 2500000, 59251 / 5000000],
        B' := 9792 / 25,
        cert := { m := 783, r := 9 / 25, t := 4 }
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
        B' := 15171 / 40,
        cert := { m := 758, r := 11 / 20, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (199 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (71 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 210, 33 / 2000, 31 / 1000, 203 / 4000, 33 / 500, 41 / 500, 47 / 500, 229 / 2000, 259 / 2000],
        ds := [453 / 5000000, 9981 / 10000000, 27547 / 10000000, 45633 / 10000000, 15211 / 2500000, 40563 / 5000000, 108169 / 10000000, 72113 / 5000000, 96151 / 5000000],
        B' := 71291 / 200,
        cert := { m := 712, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (47 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .pdd (111 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (131 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (2843 / 1000) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (363 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (457 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (143 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 6), .pdd (4) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (549 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (701 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (441 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (183 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (64 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 203 / 4000, 33 / 500, 331 / 4000, 203 / 2000, 49 / 400, 147 / 1000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 9503 / 2000000, 7121 / 1000000, 24913 / 2500000, 138173 / 10000000, 188141 / 10000000, 264083 / 10000000],
        B' := 8397 / 25,
        cert := { m := 671, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (259 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (291 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (467 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (21 / 4) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (601 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((6, 5), .pdd (116 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (136 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (154 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (171 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (319 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (387 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (453 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (257 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (247 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (599 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (701 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 3), .pdd (287 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (349 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (847 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 183800000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 203 / 4000, 33 / 500, 331 / 4000, 203 / 2000, 49 / 400, 147 / 1000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4751 / 1000000, 7121 / 1000000, 1993 / 200000, 13817 / 1000000, 9407 / 500000, 3301 / 125000],
        B' := 32921 / 100,
        cert := { m := 658, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (199 / 100) { m := 671, r := 0, t := 1 } 336 0 0 1),
        ((1, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i1_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_8 chain_14_G_i1_r4 = true := by
  decide +kernel

def chain_14_G_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 1973,
  Dcell := 7605,
  W_lo := 27 / 16,
  W_hi := 15 / 8,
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
        ((3, 11), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [1 / 210, 39 / 2000, 149 / 4000, 203 / 4000, 33 / 500, 331 / 4000, 203 / 2000, 49 / 400],
        ds := [453 / 5000000, 14301 / 10000000, 37629 / 10000000, 50173 / 10000000, 7121 / 1000000, 24913 / 2500000, 138173 / 10000000, 188141 / 10000000],
        B' := 16869 / 50,
        cert := { m := 674, r := 19 / 25, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (101 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (66 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (79 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (213 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (559 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (139 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (156 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (411 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (54 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (67 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (801 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (56 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (74 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (97 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (843 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (133 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (187 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (123 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (131 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (207 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (289 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 168540000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 203 / 4000, 33 / 500, 331 / 4000, 203 / 2000, 49 / 400],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4751 / 1000000, 7121 / 1000000, 1993 / 200000, 13817 / 1000000, 9407 / 500000],
        B' := 64767 / 200,
        cert := { m := 647, r := 67 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (223 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (127 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (134 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i1_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_8 chain_14_G_i1_r5 = true := by
  decide +kernel

def chain_14_G_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 27 / 16,
  W_hi := 15 / 8,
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
        ((2, 12), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (253 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (159 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 203 / 4000, 33 / 500, 331 / 4000, 203 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4751 / 1000000, 7121 / 1000000, 1993 / 200000, 13817 / 1000000],
        B' := 63197 / 200,
        cert := { m := 631, r := 97 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (213 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (56 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (127 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (52 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (111 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (102 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (22) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (361 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (197 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (212 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((6, 5), .pdd (59) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (649 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (707 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (381 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (989 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (983 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (108) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (118) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i1_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_8 chain_14_G_i1_r6 = true := by
  decide +kernel

def chain_14_G_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 27 / 16,
  W_hi := 15 / 8,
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
        Rs := [1 / 210, 47 / 2000, 149 / 4000, 203 / 4000, 33 / 500, 331 / 4000],
        ds := [453 / 5000000, 1059 / 500000, 33409 / 10000000, 9503 / 2000000, 7121 / 1000000, 24913 / 2500000],
        B' := 7951 / 25,
        cert := { m := 636, r := 2 / 25, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (11 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (63 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (173 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (209 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (489 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (579 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (731 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (883 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (208 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (56 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (141 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (17) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (101 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (149 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (201 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (253 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i1_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_8 chain_14_G_i1_r7 = true := by
  decide +kernel

def chain_14_G_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 27 / 16,
  W_hi := 15 / 8,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 203 / 4000, 33 / 500],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4751 / 1000000, 7121 / 1000000],
        B' := 59889 / 200,
        cert := { m := 598, r := 89 / 100, t := 6 }
      },
      closures := [
        ((1, 12), .pdd (9 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (343 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (143 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (797 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (133 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (151 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (84 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (219 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (128 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (291 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i1_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_8 chain_14_G_i1_r8 = true := by
  decide +kernel

def chain_14_G_i1_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 27 / 16,
  W_hi := 15 / 8,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 203 / 4000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4751 / 1000000],
        B' := 12297 / 40,
        cert := { m := 614, r := 17 / 20, t := 6 }
      },
      closures := [
        ((1, 12), .pdd (193 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (41 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (159 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (219 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (15) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (84 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (37 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i1_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_8 chain_14_G_i1_r9 = true := by
  decide +kernel

def chain_14_G_i2_r4 : WIntervalChainRat := {
  r := 4,
  X := 1092000 / 713,
  Dcell := 585,
  W_lo := 15 / 8,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 80783 / 200,
    cert := { m := 807, r := 83 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 21 / 1000, 31 / 1000, 23 / 500, 57 / 1000, 141 / 2000, 9 / 100, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 1343 / 1000000, 20797 / 10000000, 18747 / 5000000, 6249 / 1250000, 66657 / 10000000, 22219 / 2500000, 59251 / 5000000],
        B' := 78173 / 200,
        cert := { m := 781, r := 73 / 100, t := 6 }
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
        B' := 18923 / 50,
        cert := { m := 756, r := 23 / 25, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (199 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (71 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 210, 33 / 2000, 31 / 1000, 201 / 4000, 261 / 4000, 41 / 500, 47 / 500, 229 / 2000, 259 / 2000],
        ds := [453 / 5000000, 9981 / 10000000, 27547 / 10000000, 45633 / 10000000, 15211 / 2500000, 40563 / 5000000, 108169 / 10000000, 72113 / 5000000, 96151 / 5000000],
        B' := 71129 / 200,
        cert := { m := 711, r := 29 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (47 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .pdd (111 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (131 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (72 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (92 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (463 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (29 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 6), .pdd (102 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (28 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (143 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (9) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (183 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (64 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 201 / 4000, 261 / 4000, 41 / 500, 201 / 2000, 97 / 800, 291 / 2000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 9099 / 2000000, 69293 / 10000000, 98647 / 10000000, 33759 / 2500000, 92017 / 5000000, 258721 / 10000000],
        B' := 33609 / 100,
        cert := { m := 672, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (259 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (291 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (467 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (21 / 4) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (601 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((7, 4), .pdd (163 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (198 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (232 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (263 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (254 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (308 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (361 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 3), .pdd (593 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (721 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (175 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 212780000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 201 / 4000, 261 / 4000, 41 / 500, 201 / 2000, 97 / 800, 291 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4549 / 1000000, 6929 / 1000000, 1233 / 125000, 13503 / 1000000, 18403 / 1000000, 1617 / 62500],
        B' := 13177 / 40,
        cert := { m := 658, r := 17 / 20, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (49 / 25) { m := 672, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (52 / 25) { m := 672, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i2_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w17_8 chain_14_G_i2_r4 = true := by
  decide +kernel

def chain_14_G_i2_r5 : WIntervalChainRat := {
  r := 5,
  X := 59623200 / 1973,
  Dcell := 7605,
  W_lo := 15 / 8,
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
        ((3, 11), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [1 / 210, 39 / 2000, 149 / 4000, 201 / 4000, 261 / 4000, 41 / 500, 201 / 2000, 97 / 800],
        ds := [453 / 5000000, 14301 / 10000000, 9191 / 2500000, 49019 / 10000000, 69293 / 10000000, 98647 / 10000000, 33759 / 2500000, 92017 / 5000000],
        B' := 8457 / 25,
        cert := { m := 676, r := 14 / 25, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (101 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (66 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (79 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (108 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (283 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (141 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (159 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (839 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (11) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (137 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (817 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (57 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (151 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (197 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (216 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (137 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (191 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (126 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (67 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (213 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (297 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 191740000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 201 / 4000, 261 / 4000, 41 / 500, 201 / 2000, 97 / 800],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4549 / 1000000, 6929 / 1000000, 1233 / 125000, 13503 / 1000000, 18403 / 1000000],
        B' := 64943 / 200,
        cert := { m := 649, r := 43 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (217 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (57 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (491 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (26 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i2_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w17_8 chain_14_G_i2_r5 = true := by
  decide +kernel

def chain_14_G_i2_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 15 / 8,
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
        ((2, 12), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (253 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (159 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 201 / 4000, 261 / 4000, 41 / 500, 201 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4549 / 1000000, 6929 / 1000000, 1233 / 125000, 13503 / 1000000],
        B' := 31671 / 100,
        cert := { m := 633, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (213 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (56 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (127 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (52 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (111 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (207 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (223 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (369 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (401 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (433 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((6, 5), .pdd (601 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (331 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (72) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (777 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (101) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (101) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (111) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (121) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i2_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w17_8 chain_14_G_i2_r6 = true := by
  decide +kernel

def chain_14_G_i2_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 15 / 8,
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
        Rs := [1 / 210, 47 / 2000, 149 / 4000, 201 / 4000, 261 / 4000, 41 / 500],
        ds := [453 / 5000000, 1059 / 500000, 33409 / 10000000, 9099 / 2000000, 69293 / 10000000, 98647 / 10000000],
        B' := 63721 / 200,
        cert := { m := 637, r := 21 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (11 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (63 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (173 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (209 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (489 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (587 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (741 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (179 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (849 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (57 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (72 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (87 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (103 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (76 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (41 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (129 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i2_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w17_8 chain_14_G_i2_r7 = true := by
  decide +kernel

def chain_14_G_i2_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 15 / 8,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 201 / 4000, 261 / 4000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4549 / 1000000, 6929 / 1000000],
        B' := 14997 / 50,
        cert := { m := 599, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .pdd (9 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (343 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (143 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (797 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (27 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (153 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (171 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (223 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (261 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (297 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i2_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w17_8 chain_14_G_i2_r8 = true := by
  decide +kernel

def chain_14_G_i2_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 15 / 8,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 201 / 4000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4549 / 1000000],
        B' := 30773 / 100,
        cert := { m := 615, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (193 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (41 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (159 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (219 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (76 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (17) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (94 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i2_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w17_8 chain_14_G_i2_r9 = true := by
  decide +kernel

def chain_14_G_i3_r4 : WIntervalChainRat := {
  r := 4,
  X := 936000 / 703,
  Dcell := 585,
  W_lo := 17 / 8,
  W_hi := 37 / 16,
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
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 210, 33 / 2000, 31 / 1000, 1 / 20, 259 / 4000, 13 / 160, 47 / 500, 229 / 2000, 259 / 2000],
        ds := [453 / 5000000, 9981 / 10000000, 27547 / 10000000, 45633 / 10000000, 15211 / 2500000, 40563 / 5000000, 108169 / 10000000, 72113 / 5000000, 96151 / 5000000],
        B' := 70933 / 200,
        cert := { m := 709, r := 33 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (47 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .pdd (111 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (131 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (29 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (371 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (467 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (146 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 6), .pdd (413 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (567 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (29 / 4) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (228 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (122 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (373 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (51 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (131 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 1 / 20, 259 / 4000, 13 / 160, 399 / 4000, 241 / 2000, 289 / 2000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 44493 / 10000000, 13539 / 2000000, 1927 / 200000, 66963 / 5000000, 182789 / 10000000, 127187 / 5000000],
        B' := 16791 / 50,
        cert := { m := 671, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (259 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (291 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (467 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (21 / 4) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (601 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((7, 4), .pdd (166 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (202 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (236 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (268 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (517 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (627 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (367 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 3), .pdd (303 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (368 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (447 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 235430000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 1 / 20, 259 / 4000, 13 / 160, 399 / 4000, 241 / 2000, 289 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4449 / 1000000, 6769 / 1000000, 1927 / 200000, 837 / 62500, 9139 / 500000, 25437 / 1000000],
        B' := 6583 / 20,
        cert := { m := 658, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (187 / 100) { m := 671, r := 0, t := 1 } 336 0 0 1),
        ((1, 12), .pdd (199 / 100) { m := 671, r := 0, t := 1 } 336 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i3_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w37_16 chain_14_G_i3_r4 = true := by
  decide +kernel

def chain_14_G_i3_r5 : WIntervalChainRat := {
  r := 5,
  X := 3057600 / 107,
  Dcell := 7605,
  W_lo := 17 / 8,
  W_hi := 37 / 16,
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
        ((3, 11), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [1 / 210, 39 / 2000, 149 / 4000, 1 / 20, 259 / 4000, 13 / 160, 399 / 4000, 241 / 2000],
        ds := [453 / 5000000, 14301 / 10000000, 18167 / 5000000, 24223 / 5000000, 13539 / 2000000, 1927 / 200000, 66963 / 5000000, 182789 / 10000000],
        B' := 33849 / 100,
        cert := { m := 676, r := 49 / 50, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (101 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (66 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (79 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (87 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (57 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (71 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (129 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (17 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (111 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (139 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (833 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (58 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (153 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (201 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (44 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (139 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (39 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (257 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (137 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (217 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (303 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 208840000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 1 / 20, 259 / 4000, 13 / 160, 399 / 4000, 241 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4449 / 1000000, 6769 / 1000000, 1927 / 200000, 837 / 62500, 9139 / 500000],
        B' := 64983 / 200,
        cert := { m := 649, r := 83 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (213 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (56 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (509 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i3_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w37_16 chain_14_G_i3_r5 = true := by
  decide +kernel

def chain_14_G_i3_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 17 / 8,
  W_hi := 37 / 16,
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
        ((2, 12), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (253 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (159 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 1 / 20, 259 / 4000, 13 / 160, 399 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4449 / 1000000, 6769 / 1000000, 1927 / 200000, 837 / 62500],
        B' := 63451 / 200,
        cert := { m := 634, r := 51 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (213 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (56 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (127 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (52 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (111 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (104 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (112 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (187 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (407 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (439 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((6, 5), .pdd (613 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (337 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (367 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (396 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (103) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (103) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (113) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (123) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i3_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w37_16 chain_14_G_i3_r6 = true := by
  decide +kernel

def chain_14_G_i3_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 17 / 8,
  W_hi := 37 / 16,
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
        Rs := [1 / 210, 47 / 2000, 149 / 4000, 1 / 20, 259 / 4000, 13 / 160],
        ds := [453 / 5000000, 1059 / 500000, 16693 / 5000000, 8903 / 2000000, 13539 / 2000000, 1927 / 200000],
        B' := 31909 / 100,
        cert := { m := 638, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (11 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (63 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (173 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (209 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (489 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (591 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (373 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (901 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (43 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (58 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (73 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (88 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (21 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (31 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (209 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (263 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i3_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w37_16 chain_14_G_i3_r7 = true := by
  decide +kernel

def chain_14_G_i3_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 17 / 8,
  W_hi := 37 / 16,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 1 / 20, 259 / 4000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4449 / 1000000, 6769 / 1000000],
        B' := 15013 / 50,
        cert := { m := 600, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (9 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (343 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (143 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (797 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (68 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (77 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (86 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (227 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (53 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (301 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i3_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w37_16 chain_14_G_i3_r8 = true := by
  decide +kernel

def chain_14_G_i3_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 17 / 8,
  W_hi := 37 / 16,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 1 / 20],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4449 / 1000000],
        B' := 61577 / 200,
        cert := { m := 615, r := 77 / 100, t := 6 }
      },
      closures := [
        ((1, 12), .pdd (193 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (41 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (159 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (219 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (153 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (86 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (189 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i3_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w37_16 chain_14_G_i3_r9 = true := by
  decide +kernel

def chain_14_G_i4_r4 : WIntervalChainRat := {
  r := 4,
  X := 1911000 / 1579,
  Dcell := 585,
  W_lo := 37 / 16,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 80453 / 200,
    cert := { m := 804, r := 53 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 21 / 1000, 31 / 1000, 23 / 500, 57 / 1000, 141 / 2000, 9 / 100, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 1343 / 1000000, 20797 / 10000000, 18747 / 5000000, 6249 / 1250000, 66657 / 10000000, 22219 / 2500000, 59251 / 5000000],
        B' := 77843 / 200,
        cert := { m := 778, r := 43 / 100, t := 4 }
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
        B' := 75363 / 200,
        cert := { m := 753, r := 63 / 100, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (199 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (71 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 210, 33 / 2000, 31 / 1000, 199 / 4000, 129 / 2000, 323 / 4000, 47 / 500, 229 / 2000, 259 / 2000],
        ds := [453 / 5000000, 9981 / 10000000, 27547 / 10000000, 45633 / 10000000, 15211 / 2500000, 40563 / 5000000, 108169 / 10000000, 72113 / 5000000, 96151 / 5000000],
        B' := 70799 / 200,
        cert := { m := 707, r := 99 / 100, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (47 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .pdd (111 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (131 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (73 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (187 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (47 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (147 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 6), .pdd (104 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (571 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (73 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (459 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (99 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (189 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (52 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (133 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 199 / 4000, 129 / 2000, 323 / 4000, 99 / 1000, 239 / 2000, 287 / 2000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 8699 / 2000000, 337 / 50000, 94403 / 10000000, 32801 / 2500000, 11197 / 625000, 126227 / 5000000],
        B' := 16791 / 50,
        cert := { m := 671, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (259 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (291 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (467 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (21 / 4) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (601 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((7, 4), .pdd (339 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (411 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (481 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (273 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (529 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (321 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (376 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 3), .pdd (619 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (753 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (913 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 259070000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 129 / 2000, 323 / 4000, 99 / 1000, 239 / 2000, 287 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 337 / 50000, 59 / 6250, 41 / 3125, 3583 / 200000, 5049 / 200000],
        B' := 6583 / 20,
        cert := { m := 658, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (183 / 100) { m := 671, r := 0, t := 1 } 336 0 0 1),
        ((1, 12), .pdd (49 / 25) { m := 671, r := 0, t := 1 } 336 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i4_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w5_2 chain_14_G_i4_r4 = true := by
  decide +kernel

def chain_14_G_i4_r5 : WIntervalChainRat := {
  r := 5,
  X := 298116000 / 11477,
  Dcell := 7605,
  W_lo := 37 / 16,
  W_hi := 5 / 2,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 79023 / 200,
    cert := { m := 790, r := 23 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 47 / 2000, 81 / 2000, 107 / 2000, 7 / 100, 147 / 2000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 8399 / 5000000, 29927 / 10000000, 39903 / 10000000, 10641 / 2000000, 70941 / 10000000, 17167 / 1250000],
        B' := 18459 / 50,
        cert := { m := 738, r := 9 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (46 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (129 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [1 / 210, 39 / 2000, 149 / 4000, 199 / 4000, 129 / 2000, 323 / 4000, 99 / 1000, 239 / 2000],
        ds := [453 / 5000000, 14301 / 10000000, 35907 / 10000000, 11969 / 2500000, 337 / 50000, 94403 / 10000000, 32801 / 2500000, 11197 / 625000],
        B' := 67689 / 200,
        cert := { m := 676, r := 89 / 100, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (101 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (66 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (79 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (219 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (287 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (143 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (649 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (214 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (56 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (14) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (211 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (59 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (31 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (102 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (224 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (71 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (99 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (131 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (14) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (111 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (31) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 228300000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 129 / 2000, 323 / 4000, 99 / 1000, 239 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 337 / 50000, 59 / 6250, 41 / 3125, 3583 / 200000],
        B' := 16243 / 50,
        cert := { m := 649, r := 18 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (209 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (11 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (117 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (249 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i4_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w5_2 chain_14_G_i4_r5 = true := by
  decide +kernel

def chain_14_G_i4_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 37 / 16,
  W_hi := 5 / 2,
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
        ((2, 12), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (253 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (159 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 129 / 2000, 323 / 4000, 99 / 1000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 337 / 50000, 59 / 6250, 41 / 3125],
        B' := 31773 / 100,
        cert := { m := 635, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (213 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (56 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (127 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (52 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (111 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (21) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (113 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (188 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (41) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (221 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((6, 5), .pdd (621 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (683 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (372 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (401 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (105) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (104) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (115) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (125) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i4_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w5_2 chain_14_G_i4_r6 = true := by
  decide +kernel

def chain_14_G_i4_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 37 / 16,
  W_hi := 5 / 2,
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
        Rs := [1 / 210, 47 / 2000, 149 / 4000, 199 / 4000, 129 / 2000, 323 / 4000],
        ds := [453 / 5000000, 1059 / 500000, 16479 / 5000000, 8789 / 2000000, 337 / 50000, 94403 / 10000000],
        B' := 63889 / 200,
        cert := { m := 638, r := 89 / 100, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (11 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (63 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (173 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (209 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (489 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (119 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (751 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (227 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (433 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (58 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (147 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (177 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (107 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (157 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (211 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (267 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i4_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w5_2 chain_14_G_i4_r7 = true := by
  decide +kernel

def chain_14_G_i4_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 37 / 16,
  W_hi := 5 / 2,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 129 / 2000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000, 337 / 50000],
        B' := 60089 / 200,
        cert := { m := 600, r := 89 / 100, t := 6 }
      },
      closures := [
        ((1, 12), .pdd (9 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (343 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (143 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (797 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (137 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (31 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (173 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (114 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (267 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (303 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i4_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w5_2 chain_14_G_i4_r8 = true := by
  decide +kernel

def chain_14_G_i4_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 37 / 16,
  W_hi := 5 / 2,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000],
        B' := 61609 / 200,
        cert := { m := 616, r := 9 / 100, t := 2 }
      },
      closures := [
        ((1, 12), .pdd (193 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (41 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (159 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (219 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (77 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (173 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (19) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i4_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w5_2 chain_14_G_i4_r9 = true := by
  decide +kernel

def caps_14_w43_16_pairs : List (ℕ × ℕ) :=
  [(1, 80), (1, 40), (149, 4000), (199, 4000), (8, 125), (321, 4000), (197, 2000), (19, 160), (57, 400), (171, 1000), (413, 2000), (1019, 4000), (0, 1)]
def caps_14_w43_16 : List ℚ := ratCapsToList caps_14_w43_16_pairs
theorem caps_14_w43_16_ok : checkRatCapsNatDyadic 14 2048 43 16 caps_14_w43_16_pairs = true := by
  decide +kernel

def chain_14_G_i5_r4 : WIntervalChainRat := {
  r := 4,
  X := 15288000 / 13711,
  Dcell := 585,
  W_lo := 5 / 2,
  W_hi := 43 / 16,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 40169 / 100,
    cert := { m := 803, r := 19 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 21 / 1000, 31 / 1000, 23 / 500, 57 / 1000, 141 / 2000, 9 / 100, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 1343 / 1000000, 20797 / 10000000, 18747 / 5000000, 6249 / 1250000, 66657 / 10000000, 22219 / 2500000, 59251 / 5000000],
        B' := 9716 / 25,
        cert := { m := 777, r := 7 / 25, t := 6 }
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
        B' := 9406 / 25,
        cert := { m := 752, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (199 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (71 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 210, 33 / 2000, 31 / 1000, 199 / 4000, 8 / 125, 321 / 4000, 47 / 500, 229 / 2000, 259 / 2000],
        ds := [453 / 5000000, 9981 / 10000000, 27547 / 10000000, 45633 / 10000000, 15211 / 2500000, 40563 / 5000000, 108169 / 10000000, 72113 / 5000000, 96151 / 5000000],
        B' := 17671 / 50,
        cert := { m := 706, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (47 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .pdd (111 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (131 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (73 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (187 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (47 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (147 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 6), .pdd (211 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (579 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (37 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (931 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (501 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (383 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (21 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (67 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 199 / 4000, 8 / 125, 321 / 4000, 197 / 2000, 19 / 160, 57 / 400],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 8699 / 2000000, 64831 / 10000000, 93753 / 10000000, 65237 / 5000000, 87977 / 5000000, 124081 / 5000000],
        B' := 6717 / 20,
        cert := { m := 671, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (259 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (291 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (467 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (21 / 4) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (601 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((7, 4), .pdd (343 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (208 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (487 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (553 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (269 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (327 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (153 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 3), .pdd (633 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (769 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (467 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 282480000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 8 / 125, 321 / 4000, 197 / 2000, 19 / 160, 57 / 400],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6483 / 1000000, 3 / 320, 13047 / 1000000, 3519 / 200000, 1551 / 62500],
        B' := 65837 / 200,
        cert := { m := 658, r := 37 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (9 / 5) { m := 671, r := 0, t := 1 } 336 0 0 1),
        ((1, 12), .pdd (193 / 100) { m := 671, r := 0, t := 1 } 336 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i5_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w43_16 chain_14_G_i5_r4 = true := by
  decide +kernel

def chain_14_G_i5_r5 : WIntervalChainRat := {
  r := 5,
  X := 119246400 / 4873,
  Dcell := 7605,
  W_lo := 5 / 2,
  W_hi := 43 / 16,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 3947 / 10,
    cert := { m := 789, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 47 / 2000, 81 / 2000, 107 / 2000, 7 / 100, 147 / 2000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 8399 / 5000000, 29927 / 10000000, 39903 / 10000000, 10641 / 2000000, 70941 / 10000000, 17167 / 1250000],
        B' := 9219 / 25,
        cert := { m := 737, r := 13 / 25, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (46 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (129 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [1 / 210, 39 / 2000, 149 / 4000, 199 / 4000, 8 / 125, 321 / 4000, 197 / 2000, 19 / 160],
        ds := [453 / 5000000, 14301 / 10000000, 35907 / 10000000, 11969 / 2500000, 64831 / 10000000, 93753 / 10000000, 65237 / 5000000, 87977 / 5000000],
        B' := 33851 / 100,
        cert := { m := 677, r := 1 / 50, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (101 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (66 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (79 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (219 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (287 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (143 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (329 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (217 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (57 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (71 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (171 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (119 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (79 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (207 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (907 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (72 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (201 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (53 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (71 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (113 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (63 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 244700000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 8 / 125, 321 / 4000, 197 / 2000, 19 / 160],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6483 / 1000000, 3 / 320, 13047 / 1000000, 3519 / 200000],
        B' := 32493 / 100,
        cert := { m := 649, r := 43 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (103 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (217 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (459 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (49 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i5_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w43_16 chain_14_G_i5_r5 = true := by
  decide +kernel

def chain_14_G_i5_r6 : WIntervalChainRat := {
  r := 6,
  X := 775101600 / 1481,
  Dcell := 98865,
  W_lo := 5 / 2,
  W_hi := 43 / 16,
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
        ((2, 12), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (253 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (159 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 8 / 125, 321 / 4000, 197 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6483 / 1000000, 3 / 320, 13047 / 1000000],
        B' := 31809 / 100,
        cert := { m := 636, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (213 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (56 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (127 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (52 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (111 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (21) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (113 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (381 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (83 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (224 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((6, 5), .pdd (629 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (346 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (377 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (813 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (106) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (106) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (116) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (127) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i5_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w43_16 chain_14_G_i5_r6 = true := by
  decide +kernel

def chain_14_G_i5_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 5 / 2,
  W_hi := 43 / 16,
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
        Rs := [1 / 210, 47 / 2000, 149 / 4000, 199 / 4000, 8 / 125, 321 / 4000],
        ds := [453 / 5000000, 1059 / 500000, 16479 / 5000000, 8789 / 2000000, 64831 / 10000000, 93753 / 10000000],
        B' := 63953 / 200,
        cert := { m := 639, r := 53 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (11 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (63 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (173 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (209 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (489 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (119 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (751 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (227 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (439 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (59 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (149 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (18) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (54 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (159 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (107 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (27) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i5_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w43_16 chain_14_G_i5_r7 = true := by
  decide +kernel

def chain_14_G_i5_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 5 / 2,
  W_hi := 43 / 16,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 8 / 125],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000, 6483 / 1000000],
        B' := 7518 / 25,
        cert := { m := 601, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (9 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (343 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (143 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (797 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (137 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (31 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (173 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (231 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (27) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (154 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i5_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w43_16 chain_14_G_i5_r8 = true := by
  decide +kernel

def chain_14_G_i5_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 5 / 2,
  W_hi := 43 / 16,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000],
        B' := 61609 / 200,
        cert := { m := 616, r := 9 / 100, t := 2 }
      },
      closures := [
        ((1, 12), .pdd (193 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (41 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (159 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (219 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (77 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (173 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (19) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i5_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w43_16 chain_14_G_i5_r9 = true := by
  decide +kernel

def chain_14_G_i6_r4 : WIntervalChainRat := {
  r := 4,
  X := 45864000 / 47711,
  Dcell := 585,
  W_lo := 43 / 16,
  W_hi := 47 / 16,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 80131 / 200,
    cert := { m := 801, r := 31 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 21 / 1000, 31 / 1000, 23 / 500, 57 / 1000, 141 / 2000, 9 / 100, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 1343 / 1000000, 20797 / 10000000, 18747 / 5000000, 6249 / 1250000, 66657 / 10000000, 22219 / 2500000, 59251 / 5000000],
        B' := 77521 / 200,
        cert := { m := 775, r := 21 / 100, t := 4 }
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
        B' := 1876 / 5,
        cert := { m := 750, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (199 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (71 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 210, 33 / 2000, 31 / 1000, 199 / 4000, 127 / 2000, 319 / 4000, 47 / 500, 229 / 2000, 259 / 2000],
        ds := [453 / 5000000, 9981 / 10000000, 27547 / 10000000, 45633 / 10000000, 15211 / 2500000, 40563 / 5000000, 108169 / 10000000, 72113 / 5000000, 96151 / 5000000],
        B' := 17619 / 50,
        cert := { m := 704, r := 19 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (47 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .pdd (111 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (131 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (73 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (187 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (47 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (147 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 6), .pdd (107 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (587 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (15 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (236 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (127 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (194 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (53 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (68 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 199 / 4000, 127 / 2000, 319 / 4000, 391 / 4000, 59 / 500, 283 / 2000],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 8699 / 2000000, 62281 / 10000000, 93103 / 10000000, 127787 / 10000000, 8737 / 500000, 48781 / 2000000],
        B' := 16773 / 50,
        cert := { m := 670, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (259 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (291 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (467 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (21 / 4) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (601 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((7, 4), .pdd (349 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (212 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (248 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (563 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (274 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (133 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (779 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 3), .pdd (647 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (787 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (191 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 309740000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 127 / 2000, 319 / 4000, 391 / 4000, 59 / 500, 283 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 1557 / 250000, 931 / 100000, 6389 / 500000, 8737 / 500000, 2439 / 100000],
        B' := 32879 / 100,
        cert := { m := 657, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (17 / 10) { m := 670, r := 0, t := 1 } 336 0 0 1),
        ((1, 12), .pdd (183 / 100) { m := 670, r := 0, t := 1 } 336 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i6_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w47_16 chain_14_G_i6_r4 = true := by
  decide +kernel

def chain_14_G_i6_r5 : WIntervalChainRat := {
  r := 5,
  X := 66248000 / 2721,
  Dcell := 7605,
  W_lo := 43 / 16,
  W_hi := 47 / 16,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 78933 / 200,
    cert := { m := 789, r := 33 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 47 / 2000, 81 / 2000, 107 / 2000, 7 / 100, 147 / 2000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 8399 / 5000000, 29927 / 10000000, 39903 / 10000000, 10641 / 2000000, 70941 / 10000000, 17167 / 1250000],
        B' := 14749 / 40,
        cert := { m := 737, r := 9 / 20, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (46 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (129 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [1 / 210, 39 / 2000, 149 / 4000, 199 / 4000, 127 / 2000, 319 / 4000, 391 / 4000, 59 / 500],
        ds := [453 / 5000000, 14301 / 10000000, 35529 / 10000000, 11843 / 2500000, 63163 / 10000000, 93103 / 10000000, 127787 / 10000000, 8737 / 500000],
        B' := 6781 / 20,
        cert := { m := 678, r := 1 / 10, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (101 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (66 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (79 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (219 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (287 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (143 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (667 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (44 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (23 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (72 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (433 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (121 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (16) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (209 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (231 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (73 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (41 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (27) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (29 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (23) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (321 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 265580000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 127 / 2000, 319 / 4000, 391 / 4000, 59 / 500],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 1557 / 250000, 931 / 100000, 6389 / 500000, 8737 / 500000],
        B' := 16271 / 50,
        cert := { m := 650, r := 21 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (101 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (107 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (449 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (24 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i6_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w47_16 chain_14_G_i6_r5 = true := by
  decide +kernel

def chain_14_G_i6_r6 : WIntervalChainRat := {
  r := 6,
  X := 85176000 / 163,
  Dcell := 98865,
  W_lo := 43 / 16,
  W_hi := 47 / 16,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000],
    B' := 38361 / 100,
    cert := { m := 767, r := 11 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 93567000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 31 / 2000, 31 / 1000, 89 / 2000, 119 / 2000, 141 / 2000, 47 / 500],
        ds := [453 / 5000000, 4351 / 5000000, 28827 / 10000000, 9751 / 2500000, 26003 / 5000000, 34671 / 5000000, 77307 / 5000000],
        B' := 13623 / 40,
        cert := { m := 681, r := 3 / 20, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (191 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (253 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (159 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 127 / 2000, 319 / 4000, 391 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 1557 / 250000, 931 / 100000, 6389 / 500000],
        B' := 63711 / 200,
        cert := { m := 637, r := 11 / 100, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (213 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (56 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (127 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (52 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (111 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (21) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (113 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (387 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (421 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (227 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((6, 5), .pdd (637 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (701 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (382 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (823 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (108) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (108) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (119) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (129) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i6_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w47_16 chain_14_G_i6_r6 = true := by
  decide +kernel

def chain_14_G_i6_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 43 / 16,
  W_hi := 47 / 16,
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
        Rs := [1 / 210, 47 / 2000, 149 / 4000, 199 / 4000, 127 / 2000, 319 / 4000],
        ds := [453 / 5000000, 1059 / 500000, 16479 / 5000000, 8789 / 2000000, 62281 / 10000000, 93103 / 10000000],
        B' := 64019 / 200,
        cert := { m := 640, r := 19 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (11 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (63 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (173 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (209 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (489 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (119 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (751 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (227 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (89 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (12) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (151 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (91 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (109 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (161 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (217 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (137 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i6_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w47_16 chain_14_G_i6_r7 = true := by
  decide +kernel

def chain_14_G_i6_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 43 / 16,
  W_hi := 47 / 16,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 127 / 2000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000, 1557 / 250000],
        B' := 301,
        cert := { m := 602, r := 0, t := 1 }
      },
      closures := [
        ((1, 12), .pdd (9 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (343 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (143 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (797 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (137 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (31 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (173 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (117 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (137 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (156 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i6_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w47_16 chain_14_G_i6_r8 = true := by
  decide +kernel

def chain_14_G_i6_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 43 / 16,
  W_hi := 47 / 16,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000],
        B' := 61609 / 200,
        cert := { m := 616, r := 9 / 100, t := 2 }
      },
      closures := [
        ((1, 12), .pdd (193 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (41 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (159 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (219 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (77 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (173 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (19) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i6_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w47_16 chain_14_G_i6_r9 = true := by
  decide +kernel

def chain_14_G_i7_r4 : WIntervalChainRat := {
  r := 4,
  X := 2866500 / 3607,
  Dcell := 585,
  W_lo := 47 / 16,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105, 1 / 10],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000, 167783 / 10000000],
    B' := 9983 / 25,
    cert := { m := 798, r := 16 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 3434500000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 2 / 195, 21 / 1000, 31 / 1000, 23 / 500, 57 / 1000, 141 / 2000, 9 / 100, 1 / 10],
        ds := [453 / 5000000, 33 / 100000, 1343 / 1000000, 20797 / 10000000, 18747 / 5000000, 6249 / 1250000, 66657 / 10000000, 22219 / 2500000, 59251 / 5000000],
        B' := 38627 / 100,
        cert := { m := 772, r := 27 / 50, t := 6 }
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
        B' := 37387 / 100,
        cert := { m := 747, r := 37 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (199 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (71 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 210, 33 / 2000, 31 / 1000, 199 / 4000, 253 / 4000, 39 / 500, 47 / 500, 229 / 2000, 259 / 2000],
        ds := [453 / 5000000, 9981 / 10000000, 27547 / 10000000, 45633 / 10000000, 15211 / 2500000, 40563 / 5000000, 108169 / 10000000, 72113 / 5000000, 96151 / 5000000],
        B' := 7021 / 20,
        cert := { m := 702, r := 1 / 10, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (47 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .pdd (111 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (131 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (73 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (187 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (47 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (147 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 6), .pdd (431 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (591 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (189 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (19 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 383 / 4000, 231 / 2000, 111 / 800],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 8699 / 2000000, 61013 / 10000000, 83329 / 10000000, 2467 / 200000, 16687 / 1000000, 59107 / 2500000],
        B' := 67167 / 200,
        cert := { m := 671, r := 67 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (259 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (291 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (467 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (21 / 4) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (601 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((7, 4), .pdd (184 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (223 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (261 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (593 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (291 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (353 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (827 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 3), .pdd (689 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (837 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (102) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 395340000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 383 / 4000, 231 / 2000, 111 / 800],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2467 / 200000, 16687 / 1000000, 11821 / 500000],
        B' := 65833 / 200,
        cert := { m := 658, r := 33 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (167 / 100) { m := 671, r := 3 / 5, t := 4 } 336 1 16 100),
        ((1, 12), .pdd (9 / 5) { m := 671, r := 0, t := 1 } 336 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i7_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_4 chain_14_G_i7_r4 = true := by
  decide +kernel

def chain_14_G_i7_r5 : WIntervalChainRat := {
  r := 5,
  X := 596232000 / 28867,
  Dcell := 7605,
  W_lo := 47 / 16,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120, 8 / 105],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000, 48039 / 5000000],
    B' := 39351 / 100,
    cert := { m := 787, r := 1 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 749130000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 23 / 2000, 47 / 2000, 81 / 2000, 107 / 2000, 7 / 100, 147 / 2000, 47 / 500],
        ds := [453 / 5000000, 2191 / 5000000, 8399 / 5000000, 29927 / 10000000, 39903 / 10000000, 10641 / 2000000, 70941 / 10000000, 17167 / 1250000],
        B' := 14703 / 40,
        cert := { m := 735, r := 3 / 20, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (46 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (129 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [1 / 210, 39 / 2000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 383 / 4000, 231 / 2000],
        ds := [453 / 5000000, 14301 / 10000000, 8799 / 2500000, 2933 / 625000, 62571 / 10000000, 83429 / 10000000, 2467 / 200000, 16687 / 1000000],
        B' := 67887 / 200,
        cert := { m := 678, r := 87 / 100, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (101 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (66 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (79 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (219 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (287 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (143 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (168 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (443 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (58 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (29 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (907 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (127 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (167 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (219 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (973 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (77 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (43 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (142 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (77 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (122 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (341 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 330730000000000000000000,
      nextRow := {
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 383 / 4000, 231 / 2000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2467 / 200000, 16687 / 1000000],
        B' := 8144 / 25,
        cert := { m := 651, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (48 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (51 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (423 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (91 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i7_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_4 chain_14_G_i7_r5 = true := by
  decide +kernel

def chain_14_G_i7_r6 : WIntervalChainRat := {
  r := 6,
  X := 7751016000 / 16213,
  Dcell := 98865,
  W_lo := 47 / 16,
  W_hi := 15 / 4,
  initRow := {
    Rs := [1 / 210, 2 / 195, 1 / 60, 4 / 165, 1 / 30, 2 / 45, 7 / 120],
    ds := [453 / 5000000, 33 / 100000, 3451 / 5000000, 2479 / 2000000, 10467 / 5000000, 8641 / 2500000, 57093 / 10000000],
    B' := 38299 / 100,
    cert := { m := 765, r := 49 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 93567000000000000000000000,
      nextRow := {
        Rs := [1 / 210, 31 / 2000, 31 / 1000, 89 / 2000, 119 / 2000, 141 / 2000, 47 / 500],
        ds := [453 / 5000000, 4351 / 5000000, 28827 / 10000000, 9751 / 2500000, 26003 / 5000000, 34671 / 5000000, 77307 / 5000000],
        B' := 67991 / 200,
        cert := { m := 679, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (191 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (253 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (159 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 383 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2467 / 200000],
        B' := 3191 / 10,
        cert := { m := 638, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (213 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (56 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (479 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (127 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (52 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (111 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (21) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (113 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (389 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (212 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (457 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((6, 5), .pdd (334 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (147 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (80) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (863 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 4), .pdd (114) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (113) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (125) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (136) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i7_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_4 chain_14_G_i7_r6 = true := by
  decide +kernel

def chain_14_G_i7_r7 : WIntervalChainRat := {
  r := 7,
  X := 10076320800 / 1103,
  Dcell := 1285245,
  W_lo := 47 / 16,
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
        Rs := [1 / 210, 47 / 2000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500],
        ds := [453 / 5000000, 1059 / 500000, 16479 / 5000000, 8789 / 2000000, 61013 / 10000000, 83329 / 10000000],
        B' := 64203 / 200,
        cert := { m := 642, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (11 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (63 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (173 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (209 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (489 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (119 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (751 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (227 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (224 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (12) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (76 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (92 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (23 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (169 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (227 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (287 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i7_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_4 chain_14_G_i7_r7 = true := by
  decide +kernel

def chain_14_G_i7_r8 : WIntervalChainRat := {
  r := 8,
  X := 129540970720 / 407,
  Dcell := 33046166,
  W_lo := 47 / 16,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000],
        B' := 60229 / 200,
        cert := { m := 602, r := 29 / 100, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (9 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (343 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (143 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (797 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (137 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (31 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (173 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (118 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (138 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (157 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i7_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_4 chain_14_G_i7_r8 = true := by
  decide +kernel

def chain_14_G_i7_r9 : WIntervalChainRat := {
  r := 9,
  X := 207848187710800 / 1487,
  Dcell := 10604499373,
  W_lo := 47 / 16,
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000],
        B' := 61609 / 200,
        cert := { m := 616, r := 9 / 100, t := 2 }
      },
      closures := [
        ((1, 12), .pdd (193 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (41 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (159 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (219 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (77 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (173 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (19) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i7_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w15_4 chain_14_G_i7_r9 = true := by
  decide +kernel

def chain_14_G_i8_r4 : WIntervalChainRat := {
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
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 210, 33 / 2000, 31 / 1000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 259 / 2000],
        ds := [453 / 5000000, 9981 / 10000000, 27547 / 10000000, 45633 / 10000000, 15211 / 2500000, 40563 / 5000000, 108169 / 10000000, 72113 / 5000000, 96151 / 5000000],
        B' := 69407 / 200,
        cert := { m := 694, r := 7 / 100, t := 2 }
      },
      closures := [
        ((2, 11), .pdd (47 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .pdd (111 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (131 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (73 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (187 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (47 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .pdd (147 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 6), .pdd (431 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (591 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (189 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (19 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (133 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (813 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (56 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (143 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [7 / 1000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200],
        ds := [1959 / 10000000, 717 / 312500, 239 / 78125, 8699 / 2000000, 61013 / 10000000, 83329 / 10000000, 111951 / 10000000, 155421 / 10000000, 109109 / 5000000],
        B' := 66711 / 200,
        cert := { m := 667, r := 11 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (259 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (291 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (467 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (21 / 4) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (601 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((9, 3), .pdd (751 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 4), .pdd (456 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((9, 5), .pdd (111) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 506710000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000, 27 / 200],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000, 7771 / 500000, 21821 / 1000000],
        B' := 32771 / 100,
        cert := { m := 655, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (36 / 25) { m := 667, r := 0, t := 1 } 334 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i8_r4_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w7_1 chain_14_G_i8_r4 = true := by
  decide +kernel

def chain_14_G_i8_r5 : WIntervalChainRat := {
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
        ((3, 11), .pdd (82 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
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
        Rs := [1 / 210, 39 / 2000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000],
        ds := [453 / 5000000, 14301 / 10000000, 8799 / 2500000, 2933 / 625000, 62571 / 10000000, 83429 / 10000000, 111951 / 10000000, 155421 / 10000000],
        B' := 67319 / 200,
        cert := { m := 673, r := 19 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (101 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (59 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (66 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (79 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (219 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (287 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (143 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (168 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (443 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (58 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (29 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (907 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (127 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (167 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (219 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 5), .pdd (16) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 6), .pdd (112 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((7, 7), .pdd (59 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 4), .pdd (82 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 5), .pdd (259 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((8, 6), .pdd (181 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    },
    {
      lamPrev := 391250000000000000000000,
      nextRow := {
        Rs := [3 / 250, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000, 113 / 1000],
        ds := [23 / 40000, 1923 / 1000000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000, 7771 / 500000],
        B' := 32331 / 100,
        cert := { m := 646, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (181 / 100) { m := 673, r := 0, t := 1 } 337 1 4 10),
        ((1, 12), .pdd (193 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (77 / 20) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (209 / 50) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i8_r5_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w7_1 chain_14_G_i8_r5 = true := by
  decide +kernel

def chain_14_G_i8_r6 : WIntervalChainRat := {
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
        ((2, 12), .pdd (113 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (253 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (159 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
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
        Rs := [1 / 80, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500, 377 / 4000],
        ds := [39 / 62500, 937 / 500000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000, 2083 / 250000, 2239 / 200000],
        B' := 12663 / 40,
        cert := { m := 633, r := 3 / 20, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (103 / 50) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((1, 12), .pdd (109 / 50) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (461 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (123 / 25) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (997 / 100) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (107 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (20) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (217 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (367 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (202 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (219 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 }),
        ((6, 5), .pdd (621 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (693 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (381 / 5) { m := 673, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (827 / 10) { m := 673, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i8_r6_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w7_1 chain_14_G_i8_r6 = true := by
  decide +kernel

def chain_14_G_i8_r7 : WIntervalChainRat := {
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
        Rs := [1 / 210, 47 / 2000, 149 / 4000, 199 / 4000, 253 / 4000, 39 / 500],
        ds := [453 / 5000000, 1059 / 500000, 16479 / 5000000, 8789 / 2000000, 61013 / 10000000, 83329 / 10000000],
        B' := 63993 / 200,
        cert := { m := 639, r := 93 / 100, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (11 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .pdd (63 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (173 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (209 / 50) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .pdd (489 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (119 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (751 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (227 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (224 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (12) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (76 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .pdd (92 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 5), .pdd (23 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 6), .pdd (169 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 7), .pdd (227 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((6, 8), .pdd (287 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1)
      ]
    }
  ]
}

theorem chain_14_G_i8_r7_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w7_1 chain_14_G_i8_r7 = true := by
  decide +kernel

def chain_14_G_i8_r8 : WIntervalChainRat := {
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000, 253 / 4000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000, 6101 / 1000000],
        B' := 60229 / 200,
        cert := { m := 602, r := 29 / 100, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (9 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (343 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (143 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (797 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (137 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (31 / 2) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (173 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((5, 6), .pdd (118 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 7), .pdd (138 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 8), .pdd (157 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((5, 9), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i8_r8_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w7_1 chain_14_G_i8_r8 = true := by
  decide +kernel

def chain_14_G_i8_r9 : WIntervalChainRat := {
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
        Rs := [23 / 2000, 1 / 40, 149 / 4000, 199 / 4000],
        ds := [33 / 62500, 197 / 100000, 3049 / 1000000, 4349 / 1000000],
        B' := 61609 / 200,
        cert := { m := 616, r := 9 / 100, t := 2 }
      },
      closures := [
        ((1, 12), .pdd (193 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((1, 13), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 9), .pdd (377 / 100) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 10), .pdd (41 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((2, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 8), .pdd (159 / 20) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 9), .pdd (219 / 25) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((3, 10), .dmax { m := 659, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 659, r := 0, t := 1 }),
        ((4, 7), .pdd (77 / 5) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 8), .pdd (173 / 10) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 9), .pdd (19) { m := 674, r := 0, t := 1 } 337 0 0 1),
        ((4, 10), .dmax { m := 659, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_14_G_i8_r9_ok :
    checkWIntervalChainRat 14 (GcdShiftGen.dmaxTable 14) StagedCellsLow.sharpM_14 NQ_fourteen_W_G facsBase14
      B_tgt_fourteen_W_G (some B_mid3_fourteen_W_G) caps_14_w7_1 chain_14_G_i8_r9 = true := by
  decide +kernel

private def Wlo_14_G (iv : Fin 9) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | 1 => 27 / 16
  | 2 => 15 / 8
  | 3 => 17 / 8
  | 4 => 37 / 16
  | 5 => 5 / 2
  | 6 => 43 / 16
  | 7 => 47 / 16
  | _ => 15 / 4

private def Whi_14_G (iv : Fin 9) : ℚ :=
  match iv.1 with
  | 0 => 27 / 16
  | 1 => 15 / 8
  | 2 => 17 / 8
  | 3 => 37 / 16
  | 4 => 5 / 2
  | 5 => 43 / 16
  | 6 => 47 / 16
  | 7 => 15 / 4
  | _ => 7

private def capsOf_14_G (iv : Fin 9) : List ℚ :=
  match iv.1 with
  | 0 => caps_14_w27_16
  | 1 => caps_14_w15_8
  | 2 => caps_14_w17_8
  | 3 => caps_14_w37_16
  | 4 => caps_14_w5_2
  | 5 => caps_14_w43_16
  | 6 => caps_14_w47_16
  | 7 => caps_14_w15_4
  | _ => caps_14_w7_1

private def chainOf_14_G (iv : Fin 9) (c : Fin 6) : WIntervalChainRat :=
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
  | 2, 0 => chain_14_G_i2_r4
  | 2, 1 => chain_14_G_i2_r5
  | 2, 2 => chain_14_G_i2_r6
  | 2, 3 => chain_14_G_i2_r7
  | 2, 4 => chain_14_G_i2_r8
  | 2, _ => chain_14_G_i2_r9
  | 3, 0 => chain_14_G_i3_r4
  | 3, 1 => chain_14_G_i3_r5
  | 3, 2 => chain_14_G_i3_r6
  | 3, 3 => chain_14_G_i3_r7
  | 3, 4 => chain_14_G_i3_r8
  | 3, _ => chain_14_G_i3_r9
  | 4, 0 => chain_14_G_i4_r4
  | 4, 1 => chain_14_G_i4_r5
  | 4, 2 => chain_14_G_i4_r6
  | 4, 3 => chain_14_G_i4_r7
  | 4, 4 => chain_14_G_i4_r8
  | 4, _ => chain_14_G_i4_r9
  | 5, 0 => chain_14_G_i5_r4
  | 5, 1 => chain_14_G_i5_r5
  | 5, 2 => chain_14_G_i5_r6
  | 5, 3 => chain_14_G_i5_r7
  | 5, 4 => chain_14_G_i5_r8
  | 5, _ => chain_14_G_i5_r9
  | 6, 0 => chain_14_G_i6_r4
  | 6, 1 => chain_14_G_i6_r5
  | 6, 2 => chain_14_G_i6_r6
  | 6, 3 => chain_14_G_i6_r7
  | 6, 4 => chain_14_G_i6_r8
  | 6, _ => chain_14_G_i6_r9
  | 7, 0 => chain_14_G_i7_r4
  | 7, 1 => chain_14_G_i7_r5
  | 7, 2 => chain_14_G_i7_r6
  | 7, 3 => chain_14_G_i7_r7
  | 7, 4 => chain_14_G_i7_r8
  | 7, _ => chain_14_G_i7_r9
  | _, 0 => chain_14_G_i8_r4
  | _, 1 => chain_14_G_i8_r5
  | _, 2 => chain_14_G_i8_r6
  | _, 3 => chain_14_G_i8_r7
  | _, 4 => chain_14_G_i8_r8
  | _, _ => chain_14_G_i8_r9

private def ivList_14_G : List (Fin 9) := List.finRange 9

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
    330 0 0 1 modulus_fourteen_W_G primes_fourteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_fourteen_W_G.toFinset, q) = NQ_fourteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_fourteen_W_G_eq.symm)
  have hlog_ge : (B_tgt_fourteen_W_G : ℝ) ≤ Real.log ((360360 * NQ_fourteen_W_G : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 14 → ℕ, IsCounterexample v → IsPrimitive v →
      360360 * NQ_fourteen_W_G ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_14_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 14) (M := 2048)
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
    by_cases h0 : w ≤ (27 / 16 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_14_G], by norm_num [Wlo_14_G]; linarith, by norm_num [Whi_14_G]; linarith⟩
    · push Not at h0
      by_cases h1 : w ≤ (15 / 8 : ℝ)
      · exact ⟨⟨1, by omega⟩, by simp [ivList_14_G], by norm_num [Wlo_14_G]; linarith, by norm_num [Whi_14_G]; linarith⟩
      · push Not at h1
        by_cases h2 : w ≤ (17 / 8 : ℝ)
        · exact ⟨⟨2, by omega⟩, by simp [ivList_14_G], by norm_num [Wlo_14_G]; linarith, by norm_num [Whi_14_G]; linarith⟩
        · push Not at h2
          by_cases h3 : w ≤ (37 / 16 : ℝ)
          · exact ⟨⟨3, by omega⟩, by simp [ivList_14_G], by norm_num [Wlo_14_G]; linarith, by norm_num [Whi_14_G]; linarith⟩
          · push Not at h3
            by_cases h4 : w ≤ (5 / 2 : ℝ)
            · exact ⟨⟨4, by omega⟩, by simp [ivList_14_G], by norm_num [Wlo_14_G]; linarith, by norm_num [Whi_14_G]; linarith⟩
            · push Not at h4
              by_cases h5 : w ≤ (43 / 16 : ℝ)
              · exact ⟨⟨5, by omega⟩, by simp [ivList_14_G], by norm_num [Wlo_14_G]; linarith, by norm_num [Whi_14_G]; linarith⟩
              · push Not at h5
                by_cases h6 : w ≤ (47 / 16 : ℝ)
                · exact ⟨⟨6, by omega⟩, by simp [ivList_14_G], by norm_num [Wlo_14_G]; linarith, by norm_num [Whi_14_G]; linarith⟩
                · push Not at h6
                  by_cases h7 : w ≤ (15 / 4 : ℝ)
                  · exact ⟨⟨7, by omega⟩, by simp [ivList_14_G], by norm_num [Wlo_14_G]; linarith, by norm_num [Whi_14_G]; linarith⟩
                  · push Not at h7
                    exact ⟨⟨8, by omega⟩, by simp [ivList_14_G], by norm_num [Wlo_14_G]; linarith, by norm_num [Whi_14_G]; linarith⟩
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
        exact MultiRankShapeCert.schurW (by omega) (13329 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r4_w27_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨1, hiv⟩ ⟨1, hck⟩ = chain_14_G_i1_r5 from rfl]; dsimp only [chain_14_G_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (1973 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r5 u' hu0 hu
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
        exact MultiRankShapeCert.schurW (by omega) (14973 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r4_w15_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨2, hiv⟩ ⟨1, hck⟩ = chain_14_G_i2_r5 from rfl]; dsimp only [chain_14_G_i2_r5]
        exact MultiRankShapeCert.schurW (by omega) (1973 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨2, hiv⟩ ⟨2, hck⟩ = chain_14_G_i2_r6 from rfl]; dsimp only [chain_14_G_i2_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨2, hiv⟩ ⟨3, hck⟩ = chain_14_G_i2_r7 from rfl]; dsimp only [chain_14_G_i2_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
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
    · interval_cases ck
      · rw [show chainOf_14_G ⟨3, hiv⟩ ⟨0, hck⟩ = chain_14_G_i3_r4 from rfl]; dsimp only [chain_14_G_i3_r4]
        exact MultiRankShapeCert.schurW (by omega) (34447 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r4_w17_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨3, hiv⟩ ⟨1, hck⟩ = chain_14_G_i3_r5 from rfl]; dsimp only [chain_14_G_i3_r5]
        exact MultiRankShapeCert.schurW (by omega) (4173 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r5_w17_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨3, hiv⟩ ⟨2, hck⟩ = chain_14_G_i3_r6 from rfl]; dsimp only [chain_14_G_i3_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨3, hiv⟩ ⟨3, hck⟩ = chain_14_G_i3_r7 from rfl]; dsimp only [chain_14_G_i3_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨3, hiv⟩ ⟨4, hck⟩ = chain_14_G_i3_r8 from rfl]; dsimp only [chain_14_G_i3_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨3, hiv⟩ ⟨5, hck⟩ = chain_14_G_i3_r9 from rfl]; dsimp only [chain_14_G_i3_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_14_G ⟨4, hiv⟩ ⟨0, hck⟩ = chain_14_G_i4_r4 from rfl]; dsimp only [chain_14_G_i4_r4]
        exact MultiRankShapeCert.schurW (by omega) (9474 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r4_w37_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨4, hiv⟩ ⟨1, hck⟩ = chain_14_G_i4_r5 from rfl]; dsimp only [chain_14_G_i4_r5]
        exact MultiRankShapeCert.schurW (by omega) (11477 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r5_w37_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨4, hiv⟩ ⟨2, hck⟩ = chain_14_G_i4_r6 from rfl]; dsimp only [chain_14_G_i4_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨4, hiv⟩ ⟨3, hck⟩ = chain_14_G_i4_r7 from rfl]; dsimp only [chain_14_G_i4_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨4, hiv⟩ ⟨4, hck⟩ = chain_14_G_i4_r8 from rfl]; dsimp only [chain_14_G_i4_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨4, hiv⟩ ⟨5, hck⟩ = chain_14_G_i4_r9 from rfl]; dsimp only [chain_14_G_i4_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_14_G ⟨5, hiv⟩ ⟨0, hck⟩ = chain_14_G_i5_r4 from rfl]; dsimp only [chain_14_G_i5_r4]
        exact MultiRankShapeCert.directW (by omega) (41133 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r4_w5_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨5, hiv⟩ ⟨1, hck⟩ = chain_14_G_i5_r5 from rfl]; dsimp only [chain_14_G_i5_r5]
        exact MultiRankShapeCert.schurW (by omega) (4873 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_14_r5_w39_16 u' hu0 hu (le_trans (by push_cast; norm_num : ((39 / 16 : ℚ) : ℝ) ≤ ((5 / 2 : ℚ) : ℝ)) hW)
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨5, hiv⟩ ⟨2, hck⟩ = chain_14_G_i5_r6 from rfl]; dsimp only [chain_14_G_i5_r6]
        exact MultiRankShapeCert.schurW (by omega) (1481 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨5, hiv⟩ ⟨3, hck⟩ = chain_14_G_i5_r7 from rfl]; dsimp only [chain_14_G_i5_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨5, hiv⟩ ⟨4, hck⟩ = chain_14_G_i5_r8 from rfl]; dsimp only [chain_14_G_i5_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨5, hiv⟩ ⟨5, hck⟩ = chain_14_G_i5_r9 from rfl]; dsimp only [chain_14_G_i5_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_14_G ⟨6, hiv⟩ ⟨0, hck⟩ = chain_14_G_i6_r4 from rfl]; dsimp only [chain_14_G_i6_r4]
        exact MultiRankShapeCert.directW (by omega) (47711 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r4_w43_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨6, hiv⟩ ⟨1, hck⟩ = chain_14_G_i6_r5 from rfl]; dsimp only [chain_14_G_i6_r5]
        exact MultiRankShapeCert.directW (by omega) (24489 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r5_w43_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨6, hiv⟩ ⟨2, hck⟩ = chain_14_G_i6_r6 from rfl]; dsimp only [chain_14_G_i6_r6]
        exact MultiRankShapeCert.directW (by omega) (14833 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r6_w43_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨6, hiv⟩ ⟨3, hck⟩ = chain_14_G_i6_r7 from rfl]; dsimp only [chain_14_G_i6_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨6, hiv⟩ ⟨4, hck⟩ = chain_14_G_i6_r8 from rfl]; dsimp only [chain_14_G_i6_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨6, hiv⟩ ⟨5, hck⟩ = chain_14_G_i6_r9 from rfl]; dsimp only [chain_14_G_i6_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_14_G ⟨7, hiv⟩ ⟨0, hck⟩ = chain_14_G_i7_r4 from rfl]; dsimp only [chain_14_G_i7_r4]
        exact MultiRankShapeCert.directW (by omega) (14428 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r4_w47_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨7, hiv⟩ ⟨1, hck⟩ = chain_14_G_i7_r5 from rfl]; dsimp only [chain_14_G_i7_r5]
        exact MultiRankShapeCert.directW (by omega) (28867 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r5_w47_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨7, hiv⟩ ⟨2, hck⟩ = chain_14_G_i7_r6 from rfl]; dsimp only [chain_14_G_i7_r6]
        exact MultiRankShapeCert.directW (by omega) (16213 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r6_w47_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨7, hiv⟩ ⟨3, hck⟩ = chain_14_G_i7_r7 from rfl]; dsimp only [chain_14_G_i7_r7]
        exact MultiRankShapeCert.schurW (by omega) (1103 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨7, hiv⟩ ⟨4, hck⟩ = chain_14_G_i7_r8 from rfl]; dsimp only [chain_14_G_i7_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨7, hiv⟩ ⟨5, hck⟩ = chain_14_G_i7_r9 from rfl]; dsimp only [chain_14_G_i7_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_14_G ⟨8, hiv⟩ ⟨0, hck⟩ = chain_14_G_i8_r4 from rfl]; dsimp only [chain_14_G_i8_r4]
        exact MultiRankShapeCert.directW (by omega) (5121 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r4_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨8, hiv⟩ ⟨1, hck⟩ = chain_14_G_i8_r5 from rfl]; dsimp only [chain_14_G_i8_r5]
        exact MultiRankShapeCert.directW (by omega) (5123 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r5_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨8, hiv⟩ ⟨2, hck⟩ = chain_14_G_i8_r6 from rfl]; dsimp only [chain_14_G_i8_r6]
        exact MultiRankShapeCert.directW (by omega) (6406 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r6_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨8, hiv⟩ ⟨3, hck⟩ = chain_14_G_i8_r7 from rfl]; dsimp only [chain_14_G_i8_r7]
        exact MultiRankShapeCert.directW (by omega) (12817 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_14_r7_w15_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨8, hiv⟩ ⟨4, hck⟩ = chain_14_G_i8_r8 from rfl]; dsimp only [chain_14_G_i8_r8]
        exact MultiRankShapeCert.schurW (by omega) (407 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_14_G ⟨8, hiv⟩ ⟨5, hck⟩ = chain_14_G_i8_r9 from rfl]; dsimp only [chain_14_G_i8_r9]
        exact MultiRankShapeCert.schurW (by omega) (1487 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fourteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w27_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_G, caps_14_w27_16] using hRle) (by simpa [capsOf_14_G, caps_14_w27_16] using hcap_ne) s hs
      simpa [Whi_14_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w15_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_G, caps_14_w15_8] using hRle) (by simpa [capsOf_14_G, caps_14_w15_8] using hcap_ne) s hs
      simpa [Whi_14_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w17_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_G, caps_14_w17_8] using hRle) (by simpa [capsOf_14_G, caps_14_w17_8] using hcap_ne) s hs
      simpa [Whi_14_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w37_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_G, caps_14_w37_16] using hRle) (by simpa [capsOf_14_G, caps_14_w37_16] using hcap_ne) s hs
      simpa [Whi_14_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w5_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_G, caps_14_w5_2] using hRle) (by simpa [capsOf_14_G, caps_14_w5_2] using hcap_ne) s hs
      simpa [Whi_14_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w43_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_G, caps_14_w43_16] using hRle) (by simpa [capsOf_14_G, caps_14_w43_16] using hcap_ne) s hs
      simpa [Whi_14_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w47_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_G, caps_14_w47_16] using hRle) (by simpa [capsOf_14_G, caps_14_w47_16] using hcap_ne) s hs
      simpa [Whi_14_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w15_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_14_G, caps_14_w15_4] using hRle) (by simpa [capsOf_14_G, caps_14_w15_4] using hcap_ne) s hs
      simpa [Whi_14_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_14_w7_1_ok j hj1 hjle R hR0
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
    · interval_cases ck
      · exact chain_14_G_i3_r4_ok
      · exact chain_14_G_i3_r5_ok
      · exact chain_14_G_i3_r6_ok
      · exact chain_14_G_i3_r7_ok
      · exact chain_14_G_i3_r8_ok
      · exact chain_14_G_i3_r9_ok
    · interval_cases ck
      · exact chain_14_G_i4_r4_ok
      · exact chain_14_G_i4_r5_ok
      · exact chain_14_G_i4_r6_ok
      · exact chain_14_G_i4_r7_ok
      · exact chain_14_G_i4_r8_ok
      · exact chain_14_G_i4_r9_ok
    · interval_cases ck
      · exact chain_14_G_i5_r4_ok
      · exact chain_14_G_i5_r5_ok
      · exact chain_14_G_i5_r6_ok
      · exact chain_14_G_i5_r7_ok
      · exact chain_14_G_i5_r8_ok
      · exact chain_14_G_i5_r9_ok
    · interval_cases ck
      · exact chain_14_G_i6_r4_ok
      · exact chain_14_G_i6_r5_ok
      · exact chain_14_G_i6_r6_ok
      · exact chain_14_G_i6_r7_ok
      · exact chain_14_G_i6_r8_ok
      · exact chain_14_G_i6_r9_ok
    · interval_cases ck
      · exact chain_14_G_i7_r4_ok
      · exact chain_14_G_i7_r5_ok
      · exact chain_14_G_i7_r6_ok
      · exact chain_14_G_i7_r7_ok
      · exact chain_14_G_i7_r8_ok
      · exact chain_14_G_i7_r9_ok
    · interval_cases ck
      · exact chain_14_G_i8_r4_ok
      · exact chain_14_G_i8_r5_ok
      · exact chain_14_G_i8_r6_ok
      · exact chain_14_G_i8_r7_ok
      · exact chain_14_G_i8_r8_ok
      · exact chain_14_G_i8_r9_ok

end LonelyRunner.FifteenWCerts
