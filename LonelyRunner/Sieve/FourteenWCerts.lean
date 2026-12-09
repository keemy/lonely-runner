module

public import LonelyRunner.Sieve.FlagDispatch
public import LonelyRunner.Sieve.StagedCellsLow
public import LonelyRunner.Sieve.SchurShapeWCertsLow13
public import LonelyRunner.Sieve.RelationCapsLow
public import LonelyRunner.Sieve.GenumCapsLow
public import LonelyRunner.Sieve.ProductBoundExt

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 14` (`n = 13`) Certificates

Generated deterministically by `scripts/emit_multirank_w_certs.py`.
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 2048,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 327.0000`
- **Track `P` (pure-kernel, zero `GenumCaps`):** `49` primes `[131..421]`, `ln(D · ∏ Q) = 283.7807 > B_tgt = 276.5000` across `10` `W`-intervals.
- **Track `G` (parameterized on `GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13`):** `48` primes `[131..419]`, `ln(D · ∏ Q) = 277.7381 > B_tgt = 275.5000` across `9` `W`-intervals.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.FourteenWCerts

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

/-! ## §1  Base Parameters (`D = 360360`, `M_13`) and Profile Row Caps -/

def facsBase13 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]

theorem checkDvdFacs_13_ok : PddWaste.checkDvdFacs 360360 facsBase13 = true := by
  decide +kernel

private theorem checkDvdFacs_one_ok : PddWaste.checkDvdFacs 1 [] = true := by
  decide +kernel

private theorem baseLcm_13_dvd_ce (v : Fin 13 → ℕ) (hv : IsCounterexample v) :
    360360 ∣ speedProd v := by
  rw [← baseLcm_thirteen]
  exact WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv

private theorem sharpM_13_bound_staged : ∀ x : ℝ, 0 < x → x ≤ 1 →
    x ^ 2 / (Staged.speedWeight x) ^ 13 ≤ (StagedCellsLow.sharpM_13 : ℝ) := by
  intro x hx0 hx1
  simpa [Staged.speedWeight, WeightedRounding.speedWeight] using StagedCellsLow.sharpM_13_bound x hx0 hx1

private theorem scCap13_P_rowCap_3 : ∀ a, 4 ≤ a → a ≤ 13 → scCap13 3 a ≤ 80 := by
  decide +kernel
private theorem scCap13_P_rowCap_4 : ∀ a, 5 ≤ a → a ≤ 13 → scCap13 4 a ≤ 1053 := by
  decide +kernel
private theorem scCap13_P_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 13 → scCap13 5 a ≤ 13609 := by
  decide +kernel
private theorem scCap13_P_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 13 → scCap13 6 a ≤ 153954 := by
  decide +kernel
private theorem scCap13_P_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 13 → scCap13 7 a ≤ 2464727 := by
  decide +kernel
private theorem scCap13_P_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 13 → scCap13 8 a ≤ 815730721 := by
  decide +kernel

/-- Unconditional `H₀ = 802` `r = 0` shape inequality for any `n = 13` counterexample,
reusing the exact Bernstein brackets of `ProductBoundExt.lean` (`ellipsoid_speed_product_bound_thirteen`). -/
theorem h0_shape_thirteen_802 (v : Fin 13 → ℕ) (hv : IsCounterexample v)
    (k₀ : Fin 13) (hmax : ∀ k, v k ≤ v k₀) :
    let u : Fin 13 → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    let q : Fin 13 → ℝ := fun i => Staged.speedWeight (u i)
    ((802 : ℚ) : ℝ) * (∏ i : Fin 13, u i) ^ ((2 : ℝ) / (13 : ℝ)) ≤
      (∑ i : Fin 13, u i ^ 2 / q i) * (∏ i : Fin 13, q i) := by
  refine h0_shape_of_ellipsoid_certs (n := 13) (K := 7) (p₁ := 78) (p₂ := 3) (pm := 1)
    (Cm := 5483296813179954606) (Cp := 54232392848202301334818096811495115956887216) (H₀ := 802)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hv.1 hv.2 k₀ hmax
  · -- Middle factor: `A = 90`, `B = 12`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 90) (B := 12) (r₁l := (11 / 130)) (r₁h := (16 / 189))
      (r₂l := (27 / 32)) (r₂h := (38 / 45)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (11 / 130 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (11 / 130 : ℝ) ^ 2 := by norm_num
        suffices h : (11 / 130 : ℝ) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (11 / 130 : ℝ) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            -((12 : ℝ) * ((11 / 130 : ℝ) - x) ^ 2 +
              (54 / 5 : ℝ) * x * ((11 / 130 : ℝ) - x) +
              (12 / 4225 : ℝ) * x ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (12 : ℝ) * ((11 / 130 : ℝ) - x) ^ 2 +
              (54 / 5 : ℝ) * x * ((11 / 130 : ℝ) - x) +
              (12 / 4225 : ℝ) * x ^ 2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (16 / 189 : ℝ) := by linarith
        have hb : 0 ≤ (27 / 32 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((27 / 32 : ℝ) - (16 / 189 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((27 / 32 : ℝ) - (16 / 189 : ℝ)) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((27 / 32 : ℝ) - (16 / 189 : ℝ)) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            (4 / 1701 : ℝ) * ((27 / 32 : ℝ) - x) ^ 2 +
              (48803 / 504 : ℝ) * (x - (16 / 189 : ℝ)) * ((27 / 32 : ℝ) - x) +
              (3 / 128 : ℝ) * (x - (16 / 189 : ℝ)) ^ 2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (38 / 45 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (38 / 45 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (38 / 45 : ℝ)) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (38 / 45 : ℝ)) ^ 2 *
            (-(2 * (90 : ℝ) - (12 : ℝ)) * x ^ 2 + 2 * ((90 : ℝ) - (12 : ℝ)) * x - (12 : ℝ)) =
            -((44 / 675 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (20 : ℝ) * (x - (38 / 45 : ℝ)) * ((1 : ℝ) - x) +
              (24 : ℝ) * (x - (38 / 45 : ℝ)) ^ 2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (44 / 675 : ℝ) * ((1 : ℝ) - x) ^ 2 +
              (20 : ℝ) * (x - (38 / 45 : ℝ)) * ((1 : ℝ) - x) +
              (24 : ℝ) * (x - (38 / 45 : ℝ)) ^ 2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 91`, `Ap = 88`, `Bp = 22`, `Cp = 168`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 13) (M := 91) (Ap := 88) (Bp := 22) (Cp := 168)
      (z₁l := (25 / 136)) (z₁h := (16 / 87)) (z₂l := (28 / 33)) (z₂h := (17 / 20))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (25 / 136 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (25 / 136 : ℝ) ^ 5 := by norm_num
        suffices h : (25 / 136 : ℝ) ^ 5 * pairDerivPoly 13 91 88 22 168 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (25 / 136 : ℝ) ^ 5 * pairDerivPoly 13 91 88 22 168 x =
            -((48334 : ℝ) * ((25 / 136 : ℝ) - x) ^ 5 +
              (12297285 / 68 : ℝ) * x * ((25 / 136 : ℝ) - x) ^ 4 +
              (2339402845 / 9248 : ℝ) * x ^ 2 * ((25 / 136 : ℝ) - x) ^ 3 +
              (197132565245 / 1257728 : ℝ) * x ^ 3 * ((25 / 136 : ℝ) - x) ^ 2 +
              (3103179667005 / 85525504 : ℝ) * x ^ 4 * ((25 / 136 : ℝ) - x) +
              (4039691999 / 2907867136 : ℝ) * x ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (48334 : ℝ) * ((25 / 136 : ℝ) - x) ^ 5 +
              (12297285 / 68 : ℝ) * x * ((25 / 136 : ℝ) - x) ^ 4 +
              (2339402845 / 9248 : ℝ) * x ^ 2 * ((25 / 136 : ℝ) - x) ^ 3 +
              (197132565245 / 1257728 : ℝ) * x ^ 3 * ((25 / 136 : ℝ) - x) ^ 2 +
              (3103179667005 / 85525504 : ℝ) * x ^ 4 * ((25 / 136 : ℝ) - x) +
              (4039691999 / 2907867136 : ℝ) * x ^ 5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (16 / 87 : ℝ) := by linarith
        have hb : 0 ≤ (28 / 33 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((28 / 33 : ℝ) - (16 / 87 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((28 / 33 : ℝ) - (16 / 87 : ℝ)) ^ 5 * pairDerivPoly 13 91 88 22 168 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((28 / 33 : ℝ) - (16 / 87 : ℝ)) ^ 5 * pairDerivPoly 13 91 88 22 168 x =
            (25398320906 / 1661403069 : ℝ) * ((28 / 33 : ℝ) - x) ^ 5 +
              (82673652066934 / 630187371 : ℝ) * (x - (16 / 87 : ℝ)) * ((28 / 33 : ℝ) - x) ^ 4 +
              (89108669487524 / 239036589 : ℝ) * (x - (16 / 87 : ℝ)) ^ 2 * ((28 / 33 : ℝ) - x) ^ 3 +
              (31930475589740 / 90669051 : ℝ) * (x - (16 / 87 : ℝ)) ^ 3 * ((28 / 33 : ℝ) - x) ^ 2 +
              (3808375417138 / 34391709 : ℝ) * (x - (16 / 87 : ℝ)) ^ 4 * ((28 / 33 : ℝ) - x) +
              (1767015230 / 13045131 : ℝ) * (x - (16 / 87 : ℝ)) ^ 5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (17 / 20 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (17 / 20 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (17 / 20 : ℝ)) ^ 5 * pairDerivPoly 13 91 88 22 168 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (17 / 20 : ℝ)) ^ 5 * pairDerivPoly 13 91 88 22 168 x =
            -((362278 / 3125 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (1020500989 / 40000 : ℝ) * (x - (17 / 20 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (421756361 / 4000 : ℝ) * (x - (17 / 20 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (4104098 / 25 : ℝ) * (x - (17 / 20 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (567407 / 5 : ℝ) * (x - (17 / 20 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (29360 : ℝ) * (x - (17 / 20 : ℝ)) ^ 5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (362278 / 3125 : ℝ) * ((1 : ℝ) - x) ^ 5 +
              (1020500989 / 40000 : ℝ) * (x - (17 / 20 : ℝ)) * ((1 : ℝ) - x) ^ 4 +
              (421756361 / 4000 : ℝ) * (x - (17 / 20 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 +
              (4104098 / 25 : ℝ) * (x - (17 / 20 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 +
              (567407 / 5 : ℝ) * (x - (17 / 20 : ℝ)) ^ 4 * ((1 : ℝ) - x) +
              (29360 : ℝ) * (x - (17 / 20 : ℝ)) ^ 5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-! ## §2  Unconditional Prime-Free Multi-Rank Log Bound (`< 327.0000`) -/

def B_pf_thirteen_W : ℚ := 327

def caps_13_w13_2_pairs : List (ℕ × ℕ) :=
  [(7, 500), (111, 4000), (33, 800), (111, 2000), (283, 4000), (351, 4000), (107, 1000), (259, 2000), (627, 4000), (153, 800), (239, 1000), (0, 1)]
def caps_13_w13_2 : List ℚ := ratCapsToList caps_13_w13_2_pairs
theorem caps_13_w13_2_ok : checkRatCapsNatDyadic 13 2048 13 2 caps_13_w13_2_pairs = true := by
  decide +kernel

def chain_13_pf_i0_r3 : WIntervalChainRat := {
  r := 3,
  X := 5408000 / 27279,
  Dcell := 80,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 6793 / 20,
    cert := { m := 679, r := 3 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 13466000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
        ds := [2559 / 10000000, 9321 / 10000000, 12429 / 10000000, 4143 / 2500000, 22097 / 10000000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
        B' := 8266 / 25,
        cert := { m := 661, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 654, r := 0, t := 1 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 1 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 1 }),
        ((4, 8), .dmax { m := 654, r := 0, t := 1 }),
        ((4, 9), .dmax { m := 654, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 3364700000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
        ds := [163 / 250000, 87 / 100000, 1161 / 1000000, 387 / 250000, 129 / 62500, 259 / 50000, 8927 / 1000000, 15871 / 1000000, 14919 / 500000],
        B' := 16317 / 50,
        cert := { m := 652, r := 17 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_pf_i0_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_pf_thirteen_W none caps_13_w13_2 chain_13_pf_i0_r3 = true := by
  decide +kernel

def chain_13_pf_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 71182800 / 20417,
  Dcell := 1053,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 16773 / 50,
    cert := { m := 670, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [21 / 2000, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
        ds := [4409 / 10000000, 2259 / 2500000, 753 / 625000, 3213 / 2000000, 1071 / 500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
        B' := 8093 / 25,
        cert := { m := 647, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 1 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 1 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 1 }),
        ((4, 8), .dmax { m := 654, r := 0, t := 1 }),
        ((4, 9), .dmax { m := 654, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_pf_i0_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_pf_thirteen_W none caps_13_w13_2 chain_13_pf_i0_r4 = true := by
  decide +kernel

def chain_13_pf_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 3271 / 10,
    cert := { m := 654, r := 1 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 21 / 1000, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14],
        ds := [163 / 250000, 87 / 100000, 1161 / 1000000, 387 / 250000, 129 / 62500, 259 / 50000, 8927 / 1000000],
        B' := 15689 / 50,
        cert := { m := 627, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 1 }),
        ((2, 9), .dmax { m := 654, r := 0, t := 1 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 1 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 1 }),
        ((4, 8), .dmax { m := 654, r := 0, t := 1 }),
        ((4, 9), .dmax { m := 654, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_pf_i0_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_pf_thirteen_W none caps_13_w13_2 chain_13_pf_i0_r5 = true := by
  decide +kernel

def chain_13_pf_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := []
}

theorem chain_13_pf_i0_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_pf_thirteen_W none caps_13_w13_2 chain_13_pf_i0_r6 = true := by
  decide +kernel

def chain_13_pf_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 6001 / 20,
    cert := { m := 600, r := 1 / 10, t := 2 }
  },
  steps := []
}

theorem chain_13_pf_i0_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_pf_thirteen_W none caps_13_w13_2 chain_13_pf_i0_r7 = true := by
  decide +kernel

def chain_13_pf_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := []
}

theorem chain_13_pf_i0_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_pf_thirteen_W none caps_13_w13_2 chain_13_pf_i0_r8 = true := by
  decide +kernel

private def Wlo_13_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_13_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 13 / 2

private def capsOf_13_pf (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_13_w13_2

private def chainOf_13_pf (iv : Fin 1) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_13_pf_i0_r3
  | _, 1 => chain_13_pf_i0_r4
  | _, 2 => chain_13_pf_i0_r5
  | _, 3 => chain_13_pf_i0_r6
  | _, 4 => chain_13_pf_i0_r7
  | _, _ => chain_13_pf_i0_r8

private def ivList_13_pf : List (Fin 1) := List.finRange 1

/-- **Unconditional Prime-Free Multi-Rank `W`-Sliced Log Bound for `n = 13` (`k = 14`):**
Proves `Real.log (speedProd v : ℝ) < 327.0000` with ZERO `GenumCaps` and ZERO `hcell`/`hcoloop`. -/
theorem log_speedProd_lt_thirteen_multirank_W
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 13 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_pf_thirteen_W : ℝ) := by
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 13) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 1) (N_Q := 1) (Q := ∅) (facs := [])
    (tab := GcdShiftGen.dmaxTable 13) (Mn := StagedCellsLow.sharpM_13)
    (B_mid := B_pf_thirteen_W) (B_prior := none)
    (by omega) (by intro q hq; simp at hq) (by simp)
    checkDvdFacs_one_ok (by simp) GcdShiftGen.checkDmaxTable_13_ok sharpM_13_bound_staged
    (fun _ h => by cases h)
    ivList_13_pf Wlo_13_pf Whi_13_pf capsOf_13_pf (fun _ => Fin 6) chainOf_13_pf
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_13_pf], by norm_num [Wlo_13_pf]; linarith, by norm_num [Whi_13_pf]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (3 : ℝ) ≤ rieszDelta 13 := by
      have h := LonelyRunner.rieszDelta_thirteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge3
      (n := 13) (r_hi := 8) (by omega) hδ
      scCap13 815730721 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap13 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap13 r a ≤ (chainOf_13_pf iv ⟨r - 3, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap13 3 a ≤ 80 := scCap13_P_rowCap_3 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap13 4 a ≤ 1053 := scCap13_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap13 5 a ≤ 13609 := scCap13_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap13 6 a ≤ 153954 := scCap13_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap13 7 a ≤ 2464727 := scCap13_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap13 8 a ≤ 815730721 := scCap13_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_13_pf iv ⟨r - 3, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 3, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 13) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_13_pf iv ⟨5, by omega⟩).r = 8 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_13_pf iv ⟨5, by omega⟩).Dcell = 815730721 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 8),
          ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_13_pf ⟨0, hiv⟩ ⟨0, hck⟩ = chain_13_pf_i0_r3 from rfl]; dsimp only [chain_13_pf_i0_r3]
        exact MultiRankShapeCert.schurW (by omega) (27279 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r3 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_pf ⟨0, hiv⟩ ⟨1, hck⟩ = chain_13_pf_i0_r4 from rfl]; dsimp only [chain_13_pf_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (20417 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_pf ⟨0, hiv⟩ ⟨2, hck⟩ = chain_13_pf_i0_r5 from rfl]; dsimp only [chain_13_pf_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_pf ⟨0, hiv⟩ ⟨3, hck⟩ = chain_13_pf_i0_r6 from rfl]; dsimp only [chain_13_pf_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_pf ⟨0, hiv⟩ ⟨4, hck⟩ = chain_13_pf_i0_r7 from rfl]; dsimp only [chain_13_pf_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_pf ⟨0, hiv⟩ ⟨5, hck⟩ = chain_13_pf_i0_r8 from rfl]; dsimp only [chain_13_pf_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w13_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_pf, caps_13_w13_2] using hRle) (by simpa [capsOf_13_pf, caps_13_w13_2] using hcap_ne) s hs
      simpa [Whi_13_pf] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_13_pf_i0_r3_ok
      · exact chain_13_pf_i0_r4_ok
      · exact chain_13_pf_i0_r5_ok
      · exact chain_13_pf_i0_r6_ok
      · exact chain_13_pf_i0_r7_ok
      · exact chain_13_pf_i0_r8_ok

/-! ## §3  Track `P` (Pure-Kernel, Zero `GenumCaps`, `49` primes, `B_tgt = 276.5000`) -/

def B_tgt_thirteen_W_P : ℚ := 553 / 2
def primes_thirteen_W_P : List ℕ := [
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
  223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 383, 389, 401, 409, 419,
  421
]
def NQ_thirteen_W_P : ℕ := 4871654848383042311019157764110435433106573961858821624307647587748505161434684386698330929953101376975014102784034961
def modulus_thirteen_W_P : ℕ := 1755549541163313127198863691874836512674284992895444960535503884721051319974602865590610533917899612206716082079254838545960

theorem primes_thirteen_W_P_primeCert_ok :
    StagedCells.checkPrimeCert 360360 B_tgt_thirteen_W_P primes_thirteen_W_P
      277 0 0 1 modulus_thirteen_W_P = true := by
  decide +kernel

private theorem mod_thirteen_W_P_eq : 360360 * NQ_thirteen_W_P = modulus_thirteen_W_P := by
  decide +kernel

def B_mid0_thirteen_W_P : ℚ := 287

def chain_13_P_m0_r0 : WIntervalChainRat := {
  r := 0,
  X := 338 / 401,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
    B' := 33981 / 100,
    cert := { m := 679, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 40555000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 1 / 40, 3 / 80, 101 / 2000, 67 / 1000, 39 / 500, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 223 / 500000, 19329 / 10000000, 15623 / 5000000, 11377 / 2500000, 30339 / 5000000, 10113 / 1250000, 119439 / 10000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 8256 / 25,
        cert := { m := 660, r := 12 / 25, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (1520) { m := 679, r := 3 / 5, t := 2 } 340 1 1 10),
        ((3, 10), .dmax { m := 574, r := 0, t := 1 }),
        ((4, 8), .pdd (6170) { m := 679, r := 0, t := 1 } 340 0 0 1),
        ((4, 9), .pdd (3230) { m := 679, r := 0, t := 1 } 340 0 0 1),
        ((5, 7), .pdd (29700) { m := 679, r := 0, t := 1 } 340 0 0 1),
        ((5, 8), .pdd (12500) { m := 679, r := 0, t := 1 } 340 0 0 1),
        ((6, 6), .pdd (177000) { m := 679, r := 0, t := 1 } 340 0 0 1),
        ((6, 7), .pdd (52000) { m := 679, r := 0, t := 1 } 340 0 0 1),
        ((7, 5), .pdd (2270000) { m := 679, r := 3 / 5, t := 2 } 340 1 19 100),
        ((7, 6), .pdd (360000) { m := 679, r := 0, t := 1 } 340 0 0 1)
      ]
    },
    {
      lamPrev := 9307900000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 99 / 2000, 133 / 2000, 71 / 1000, 181 / 2000, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 34371 / 10000000, 45829 / 10000000, 30553 / 5000000, 3259 / 400000, 54317 / 5000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 16333 / 50,
        cert := { m := 653, r := 8 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 574, r := 0, t := 1 }),
        ((3, 9), .pdd (620) { m := 660, r := 0, t := 1 } 331 0 0 1),
        ((3, 10), .dmax { m := 574, r := 0, t := 1 }),
        ((4, 7), .pdd (3540) { m := 660, r := 2 / 5, t := 2 } 331 4 19 100),
        ((4, 8), .pdd (1720) { m := 660, r := 0, t := 1 } 331 0 0 1),
        ((4, 9), .pdd (1010) { m := 660, r := 0, t := 1 } 331 0 0 1),
        ((5, 6), .pdd (17900) { m := 660, r := 2 / 5, t := 2 } 331 16 475 10000),
        ((5, 7), .pdd (6500) { m := 660, r := 0, t := 1 } 331 0 0 1),
        ((5, 8), .pdd (3160) { m := 660, r := 0, t := 1 } 331 0 0 1),
        ((6, 5), .pdd (209000) { m := 660, r := 2 / 5, t := 2 } 331 8 95 1000),
        ((6, 6), .pdd (45000) { m := 660, r := 0, t := 1 } 331 0 0 1),
        ((6, 7), .pdd (16300) { m := 660, r := 0, t := 1 } 331 0 0 1),
        ((7, 5), .pdd (334000) { m := 660, r := 0, t := 1 } 331 0 0 1),
        ((7, 6), .pdd (72000) { m := 660, r := 0, t := 1 } 331 0 0 1)
      ]
    },
    {
      lamPrev := 5365600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 4 / 125, 101 / 2000, 67 / 1000, 33 / 400, 181 / 2000, 13 / 125, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 6081 / 10000000, 15347 / 5000000, 20463 / 5000000, 6821 / 1250000, 36379 / 5000000, 97011 / 10000000, 32337 / 2500000, 228561 / 10000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 16057 / 50,
        cert := { m := 642, r := 7 / 25, t := 4 }
      },
      closures := [
        ((3, 8), .pdd (661) { m := 653, r := 0, t := 1 } 327 1 3 10),
        ((3, 9), .pdd (403) { m := 653, r := 0, t := 1 } 327 0 0 1),
        ((3, 10), .dmax { m := 574, r := 0, t := 1 }),
        ((4, 7), .pdd (2330) { m := 653, r := 0, t := 1 } 327 0 0 1),
        ((4, 8), .pdd (1200) { m := 653, r := 0, t := 1 } 327 0 0 1),
        ((4, 9), .dmax { m := 574, r := 0, t := 1 }),
        ((5, 6), .pdd (11100) { m := 653, r := 0, t := 1 } 327 0 0 1),
        ((5, 7), .pdd (4360) { m := 653, r := 0, t := 1 } 327 0 0 1),
        ((5, 8), .pdd (2240) { m := 653, r := 0, t := 1 } 327 0 0 1),
        ((6, 5), .pdd (85100) { m := 653, r := 3 / 10, t := 2 } 327 2 17 100),
        ((6, 6), .pdd (20600) { m := 653, r := 0, t := 1 } 327 0 0 1),
        ((6, 7), .pdd (8080) { m := 653, r := 0, t := 1 } 327 0 0 1),
        ((8, 4), .pdd (3720000) { m := 653, r := 3 / 10, t := 2 } 327 4 85 1000),
        ((8, 5), .pdd (345000) { m := 653, r := 0, t := 1 } 327 0 0 1)
      ]
    },
    {
      lamPrev := 2295000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 9 / 500, 3 / 80, 101 / 2000, 67 / 1000, 351 / 4000, 183 / 2000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 11751 / 10000000, 33283 / 10000000, 22189 / 5000000, 59171 / 10000000, 15779 / 2000000, 52597 / 5000000, 140259 / 10000000, 187013 / 10000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 31501 / 100,
        cert := { m := 630, r := 1 / 50, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (853 / 10) { m := 642, r := 0, t := 1 } 322 2 43 100),
        ((2, 11), .dmax { m := 574, r := 0, t := 1 }),
        ((3, 8), .pdd (335) { m := 642, r := 0, t := 1 } 322 1 8 10),
        ((3, 9), .pdd (218) { m := 642, r := 0, t := 1 } 322 0 0 1),
        ((3, 10), .dmax { m := 574, r := 0, t := 1 }),
        ((6, 5), .pdd (30500) { m := 642, r := 0, t := 1 } 322 0 0 1),
        ((6, 6), .pdd (8840) { m := 642, r := 0, t := 1 } 322 0 0 1),
        ((6, 7), .pdd (3900) { m := 642, r := 0, t := 1 } 322 0 0 1),
        ((7, 4), .pdd (592000) { m := 642, r := 1 / 5, t := 2 } 322 16 537 10000),
        ((7, 5), .pdd (74000) { m := 642, r := 0, t := 1 } 322 0 0 1),
        ((7, 6), .pdd (21500) { m := 642, r := 0, t := 1 } 322 0 0 1),
        ((8, 4), .pdd (658000) { m := 642, r := 0, t := 1 } 322 1 8 10),
        ((8, 5), .pdd (82200) { m := 642, r := 0, t := 1 } 322 0 0 1)
      ]
    },
    {
      lamPrev := 892850000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 1479 / 1000000, 16563 / 5000000, 44169 / 10000000, 58893 / 10000000, 3141 / 400000, 104701 / 10000000, 69801 / 5000000, 23267 / 1250000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 7843 / 25,
        cert := { m := 627, r := 11 / 25, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (509 / 10) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((2, 11), .dmax { m := 574, r := 0, t := 1 }),
        ((3, 7), .pdd (279) { m := 630, r := 0, t := 1 } 316 8 123 1000),
        ((3, 8), .pdd (172) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((3, 9), .pdd (120) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((3, 10), .dmax { m := 574, r := 0, t := 1 }),
        ((4, 6), .pdd (1150) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((4, 7), .pdd (579) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((4, 8), .pdd (357) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((4, 9), .dmax { m := 574, r := 0, t := 1 }),
        ((5, 5), .pdd (6280) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((5, 6), .pdd (2220) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((5, 7), .pdd (1120) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((5, 8), .pdd (691) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((7, 4), .pdd (107000) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((7, 5), .pdd (18600) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((7, 6), .pdd (6600) { m := 630, r := 0, t := 1 } 316 0 0 1)
      ]
    },
    {
      lamPrev := 733160000000000000000000,
      nextRow := {
        Rs := [1 / 182, 21 / 1000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 1643 / 1000000, 33043 / 10000000, 22029 / 5000000, 7343 / 1250000, 39163 / 5000000, 20887 / 2000000, 139247 / 10000000, 185663 / 10000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 7829 / 25,
        cert := { m := 626, r := 8 / 25, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (292 / 5) { m := 627, r := 0, t := 1 } 314 1 2 10),
        ((2, 10), .pdd (224 / 5) { m := 627, r := 0, t := 1 } 314 0 0 1),
        ((2, 11), .dmax { m := 574, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 671780000000000000000000,
      nextRow := {
        Rs := [1 / 182, 11 / 500, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 363 / 200000, 6591 / 2000000, 2197 / 500000, 58587 / 10000000, 19529 / 2500000, 20831 / 2000000, 69437 / 5000000, 92583 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 31263 / 100,
        cert := { m := 625, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (54) { m := 626, r := 3 / 10, t := 2 } 314 8 105 1000),
        ((2, 10), .pdd (208 / 5) { m := 626, r := 0, t := 1 } 314 0 0 1),
        ((2, 11), .dmax { m := 574, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 619640000000000000000000,
      nextRow := {
        Rs := [1 / 182, 9 / 400, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 119 / 62500, 32909 / 10000000, 43879 / 10000000, 29253 / 5000000, 9751 / 1250000, 104011 / 10000000, 69341 / 5000000, 18491 / 1000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 15619 / 50,
        cert := { m := 624, r := 19 / 25, t := 6 }
      },
      closures := [
        ((2, 9), .pdd (509 / 10) { m := 625, r := 0, t := 1 } 313 1 37 100),
        ((2, 10), .pdd (197 / 5) { m := 625, r := 0, t := 1 } 313 0 0 1),
        ((2, 11), .dmax { m := 574, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 596430000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 23 / 1000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 261 / 2000, 5 / 28, 11 / 42, 3 / 7],
        ds := [1209 / 10000000, 4987 / 2500000, 1059 / 312500, 353 / 78125, 30123 / 5000000, 80329 / 10000000, 53553 / 5000000, 142809 / 10000000, 190413 / 10000000, 1857 / 31250, 1468107 / 10000000, 2301357 / 5000000],
        B' := 6219 / 20,
        cert := { m := 621, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 574, r := 0, t := 1 }),
        ((2, 9), .pdd (246 / 5) { m := 624, r := 7 / 10, t := 2 } 313 2 31 100),
        ((2, 10), .pdd (381 / 10) { m := 624, r := 0, t := 1 } 313 0 0 1),
        ((2, 11), .dmax { m := 574, r := 0, t := 1 }),
        ((9, 3), .pdd (5660000) { m := 624, r := 7 / 10, t := 4 } 313 16 387 10000),
        ((9, 4), .pdd (219000) { m := 624, r := 0, t := 1 } 313 0 0 1)
      ]
    },
    {
      lamPrev := 478460000000000000000000,
      nextRow := {
        Rs := [3 / 500, 1 / 40, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 283 / 2000, 73 / 400, 11 / 42, 3 / 7],
        ds := [1439 / 10000000, 23557 / 10000000, 9959 / 2500000, 10623 / 2000000, 70821 / 10000000, 23607 / 2500000, 7869 / 625000, 2623 / 156250, 22383 / 1000000, 265653 / 5000000, 1411373 / 10000000, 2301357 / 5000000],
        B' := 7559 / 25,
        cert := { m := 604, r := 18 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 574, r := 0, t := 1 }),
        ((2, 9), .pdd (413 / 10) { m := 621, r := 9 / 10, t := 2 } 311 0 0 1),
        ((2, 10), .pdd (65 / 2) { m := 621, r := 0, t := 1 } 311 0 0 1),
        ((2, 11), .dmax { m := 574, r := 0, t := 1 }),
        ((9, 3), .pdd (2760000) { m := 621, r := 9 / 10, t := 4 } 311 1 5 100),
        ((9, 4), .pdd (125000) { m := 621, r := 0, t := 1 } 311 0 0 1),
        ((10, 3), .pdd (2760000) { m := 621, r := 9 / 10, t := 6 } 311 1 5 100)
      ]
    },
    {
      lamPrev := 127690000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000, 37 / 200, 11 / 42, 3 / 7],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000, 53207 / 2500000, 299193 / 10000000, 15957 / 400000, 687313 / 5000000, 2301357 / 5000000],
        B' := 29371 / 100,
        cert := { m := 587, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 574, r := 0, t := 1 }),
        ((2, 9), .pdd (191 / 10) { m := 604, r := 0, t := 1 } 303 0 0 1),
        ((2, 10), .dmax { m := 574, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 574, r := 0, t := 1 }),
        ((8, 3), .pdd (90800) { m := 604, r := 0, t := 1 } 303 0 0 1),
        ((8, 4), .pdd (10400) { m := 604, r := 0, t := 1 } 303 0 0 1),
        ((8, 5), .pdd (3600) { m := 604, r := 0, t := 1 } 303 0 0 1),
        ((9, 3), .pdd (122000) { m := 604, r := 0, t := 1 } 303 0 0 1),
        ((9, 4), .pdd (14000) { m := 604, r := 0, t := 1 } 303 0 0 1),
        ((10, 3), .pdd (161000) { m := 604, r := 0, t := 1 } 303 0 0 1)
      ]
    },
    {
      lamPrev := 33733000000000000000000,
      nextRow := {
        Rs := [3 / 250, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000, 153 / 800, 11 / 42, 3 / 7],
        ds := [23 / 40000, 2503 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000, 15599 / 500000, 48019 / 1000000, 128057 / 1000000, 460271 / 1000000],
        B' := 28821 / 100,
        cert := { m := 576, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (351 / 100) { m := 587, r := 0, t := 1 } 294 1 2 10),
        ((1, 12), .dmax { m := 574, r := 0, t := 1 }),
        ((10, 2), .pdd (254000) { m := 587, r := 0, t := 1 } 294 0 0 1),
        ((10, 3), .pdd (8620) { m := 587, r := 0, t := 1 } 294 0 0 1)
      ]
    },
    {
      lamPrev := 14470000000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000, 153 / 800, 11 / 42, 3 / 7],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000, 15599 / 500000, 48019 / 1000000, 128057 / 1000000, 460271 / 1000000],
        B' := 7169 / 25,
        cert := { m := 573, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (239 / 100) { m := 576, r := 0, t := 1 } 289 0 0 1),
        ((1, 11), .dmax { m := 574, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 574, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_m0_r0_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_mid0_thirteen_W_P none caps_13_w13_2 chain_13_P_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_thirteen_W_P_m0
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_thirteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 13 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_thirteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_thirteen_W_P primes_thirteen_W_P
    277 0 0 1 modulus_thirteen_W_P primes_thirteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_thirteen_W_P.toFinset, q) = NQ_thirteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_thirteen_W_P_eq.symm)
  have hdvd : 360360 * NQ_thirteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_13_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 13) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_thirteen_W_P) (Q := primes_thirteen_W_P.toFinset) (facs := facsBase13)
    (tab := GcdShiftGen.dmaxTable 13) (Mn := StagedCellsLow.sharpM_13)
    (B_mid := B_mid0_thirteen_W_P) (H0 := 802) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_13_ok hdvd GcdShiftGen.checkDmaxTable_13_ok sharpM_13_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_13_w13_2 chain_13_P_m0_r0
    rfl (by norm_num [chain_13_P_m0_r0]) rfl (by norm_num [chain_13_P_m0_r0])
    (fun k₀ hmax => h0_shape_thirteen_802 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_13_P_m0_r0, caps_13_w13_2] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w13_2_ok j hj1 hjle R hR0
        (by simpa [caps_13_w13_2] using hRle) (by simpa [caps_13_w13_2] using hcap_ne) s hs)
    chain_13_P_m0_r0_ok

def B_mid1_thirteen_W_P : ℚ := 285

def chain_13_P_m1_i0_r3 : WIntervalChainRat := {
  r := 3,
  X := 5408000 / 27279,
  Dcell := 80,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 6793 / 20,
    cert := { m := 679, r := 3 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 13466000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 11 / 400, 79 / 2000, 7 / 125, 67 / 1000, 181 / 2000, 2 / 21, 9 / 70],
        ds := [1207 / 10000000, 223 / 500000, 4863 / 2000000, 1621 / 500000, 23171 / 5000000, 6179 / 1000000, 82387 / 10000000, 2197 / 200000, 149191 / 5000000],
        B' := 16427 / 50,
        cert := { m := 657, r := 2 / 25, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (103 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 10), .pdd (53 / 20) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 7), .pdd (259 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 8), .pdd (88 / 25) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 9), .pdd (449 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 6), .pdd (79 / 25) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 7), .pdd (47 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 8), .pdd (319 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 6), .pdd (663 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 7), .pdd (493 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((7, 5), .pdd (137 / 25) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((7, 6), .pdd (939 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1)
      ]
    },
    {
      lamPrev := 2438100000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 63 / 2000, 101 / 2000, 67 / 1000, 351 / 4000, 181 / 2000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 8099 / 2500000, 347 / 78125, 29611 / 5000000, 78963 / 10000000, 21057 / 2000000, 71481 / 5000000, 190617 / 10000000],
        B' := 7976 / 25,
        cert := { m := 638, r := 2 / 25, t := 2 }
      },
      closures := [
        ((2, 11), .dmax { m := 570, r := 0, t := 1 }),
        ((3, 8), .pdd (227 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 9), .pdd (11 / 4) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 10), .dmax { m := 570, r := 0, t := 1 }),
        ((4, 7), .pdd (16 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 8), .pdd (203 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 9), .pdd (49 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 6), .pdd (441 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 7), .pdd (299 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 8), .pdd (379 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 5), .pdd (239 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 6), .pdd (719 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 7), .pdd (39 / 4) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((8, 4), .pdd (727 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((8, 5), .pdd (129 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1)
      ]
    },
    {
      lamPrev := 564580000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 139 / 1000],
        ds := [1207 / 10000000, 1479 / 1000000, 38857 / 10000000, 5181 / 1000000, 69081 / 10000000, 92109 / 10000000, 122813 / 10000000, 163751 / 10000000, 43667 / 2000000],
        B' := 30631 / 100,
        cert := { m := 612, r := 31 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (2) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((2, 11), .dmax { m := 570, r := 0, t := 1 }),
        ((3, 8), .pdd (287 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 9), .pdd (331 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 10), .dmax { m := 570, r := 0, t := 1 }),
        ((4, 6), .pdd (18 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 7), .pdd (113 / 25) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 8), .pdd (539 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 9), .pdd (621 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 5), .pdd (259 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 6), .pdd (349 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 7), .pdd (35 / 4) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 8), .pdd (52 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((7, 4), .pdd (103 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((7, 5), .pdd (77 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((7, 6), .pdd (207 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((9, 3), .pdd (87 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((9, 4), .pdd (61 / 2) { m := 574, r := 0, t := 1 } 287 0 0 1)
      ]
    },
    {
      lamPrev := 79675000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000, 53207 / 2500000, 311981 / 10000000],
        B' := 5801 / 20,
        cert := { m := 580, r := 1 / 10, t := 2 }
      },
      closures := [
        ((1, 12), .dmax { m := 570, r := 0, t := 1 }),
        ((2, 9), .pdd (219 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((2, 10), .pdd (62 / 25) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((2, 11), .dmax { m := 570, r := 0, t := 1 }),
        ((3, 7), .pdd (411 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 8), .pdd (453 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 9), .pdd (491 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 10), .dmax { m := 570, r := 0, t := 1 }),
        ((8, 3), .pdd (39) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((8, 4), .pdd (471 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((8, 5), .pdd (283 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((9, 3), .pdd (263 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((9, 4), .pdd (127 / 2) { m := 574, r := 0, t := 1 } 287 0 0 1)
      ]
    },
    {
      lamPrev := 6532200000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000, 15599 / 500000],
        B' := 7111 / 25,
        cert := { m := 568, r := 22 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (97 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((1, 12), .dmax { m := 570, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_m1_i0_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_mid1_thirteen_W_P (some B_mid0_thirteen_W_P) caps_13_w13_2 chain_13_P_m1_i0_r3 = true := by
  decide +kernel

def chain_13_P_m1_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 71182800 / 20417,
  Dcell := 1053,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 16773 / 50,
    cert := { m := 670, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 43 / 1000, 61 / 1000, 141 / 2000, 181 / 2000, 199 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 18907 / 5000000, 50419 / 10000000, 33613 / 5000000, 17927 / 2000000, 59757 / 5000000],
        B' := 31921 / 100,
        cert := { m := 638, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (48 / 25) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 9), .pdd (249 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 10), .dmax { m := 570, r := 0, t := 1 }),
        ((4, 7), .pdd (263 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 8), .pdd (183 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 9), .pdd (123 / 25) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 6), .pdd (317 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 7), .pdd (231 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 8), .pdd (321 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 5), .pdd (209 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 6), .pdd (139 / 20) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 7), .pdd (101 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((7, 5), .pdd (659 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((7, 6), .pdd (109 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((8, 4), .pdd (671 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((8, 5), .pdd (69 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1)
      ]
    },
    {
      lamPrev := 434160000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 60021 / 10000000, 20007 / 2500000, 21341 / 2000000, 71137 / 5000000, 189699 / 10000000],
        B' := 7377 / 25,
        cert := { m := 590, r := 4 / 25, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (21 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((2, 11), .dmax { m := 570, r := 0, t := 1 }),
        ((3, 8), .pdd (277 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 9), .pdd (69 / 20) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 10), .dmax { m := 570, r := 0, t := 1 }),
        ((4, 6), .pdd (163 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 7), .pdd (207 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 8), .pdd (521 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 9), .pdd (647 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 5), .pdd (459 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 6), .pdd (631 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 7), .pdd (803 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 8), .pdd (101 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 5), .pdd (206 / 25) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 6), .pdd (113 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 7), .pdd (72 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((7, 4), .pdd (881 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((7, 5), .pdd (68 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((7, 6), .pdd (187 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((8, 4), .pdd (72 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((8, 5), .pdd (111 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1)
      ]
    },
    {
      lamPrev := 10596000000000000000000,
      nextRow := {
        Rs := [1 / 80, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000],
        ds := [39 / 62500, 491 / 200000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000],
        B' := 14063 / 50,
        cert := { m := 562, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (179 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((1, 12), .dmax { m := 570, r := 0, t := 1 }),
        ((2, 9), .pdd (71 / 20) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((2, 10), .dmax { m := 570, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 570, r := 0, t := 1 }),
        ((3, 7), .pdd (667 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 8), .pdd (721 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 9), .dmax { m := 570, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 570, r := 0, t := 1 }),
        ((8, 3), .pdd (121) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((8, 4), .pdd (110) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((8, 5), .pdd (111) { m := 574, r := 0, t := 1 } 287 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_m1_i0_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_mid1_thirteen_W_P (some B_mid0_thirteen_W_P) caps_13_w13_2 chain_13_P_m1_i0_r4 = true := by
  decide +kernel

def chain_13_P_m1_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 3271 / 10,
    cert := { m := 654, r := 1 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 33 / 2000, 7 / 200, 101 / 2000, 67 / 1000, 351 / 4000, 181 / 2000],
        ds := [1207 / 10000000, 9681 / 10000000, 32843 / 10000000, 43791 / 10000000, 58389 / 10000000, 77853 / 10000000, 20761 / 2000000],
        B' := 15007 / 50,
        cert := { m := 600, r := 7 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (48 / 25) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((2, 11), .dmax { m := 570, r := 0, t := 1 }),
        ((3, 8), .pdd (113 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 9), .pdd (29 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 10), .dmax { m := 570, r := 0, t := 1 }),
        ((4, 7), .pdd (83 / 25) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 8), .pdd (451 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 9), .pdd (289 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 6), .pdd (417 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 7), .pdd (619 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 8), .pdd (421 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 5), .pdd (427 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 6), .pdd (34 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 7), .pdd (101 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((7, 5), .pdd (107 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((7, 6), .pdd (17) { m := 574, r := 0, t := 1 } 287 0 0 1)
      ]
    },
    {
      lamPrev := 17162000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000],
        ds := [3239 / 10000000, 27559 / 10000000, 4657 / 1250000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000],
        B' := 27831 / 100,
        cert := { m := 556, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (9 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((1, 12), .dmax { m := 570, r := 0, t := 1 }),
        ((2, 9), .pdd (31 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((2, 10), .dmax { m := 570, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 570, r := 0, t := 1 }),
        ((3, 7), .pdd (539 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 8), .pdd (619 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 9), .dmax { m := 570, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 570, r := 0, t := 1 }),
        ((4, 6), .pdd (943 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 7), .pdd (56 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 8), .pdd (129 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 9), .dmax { m := 570, r := 0, t := 1 }),
        ((5, 5), .pdd (157 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 6), .pdd (183 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 7), .pdd (217 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 8), .dmax { m := 570, r := 0, t := 1 }),
        ((7, 4), .pdd (41) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((7, 5), .pdd (467 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((7, 6), .pdd (271 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_m1_i0_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_mid1_thirteen_W_P (some B_mid0_thirteen_W_P) caps_13_w13_2 chain_13_P_m1_i0_r5 = true := by
  decide +kernel

def chain_13_P_m1_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 1 / 40, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000],
        ds := [1959 / 10000000, 23037 / 10000000, 8417 / 2000000, 28057 / 5000000, 19251 / 2500000, 107769 / 10000000],
        B' := 27229 / 100,
        cert := { m := 544, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 570, r := 0, t := 1 }),
        ((2, 9), .pdd (103 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((2, 10), .pdd (239 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((2, 11), .dmax { m := 570, r := 0, t := 1 }),
        ((3, 7), .pdd (29 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 8), .pdd (18 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 9), .pdd (43 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 10), .dmax { m := 570, r := 0, t := 1 }),
        ((4, 6), .pdd (457 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 7), .pdd (301 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 8), .pdd (747 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 9), .dmax { m := 570, r := 0, t := 1 }),
        ((5, 5), .pdd (309 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 6), .pdd (443 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 7), .pdd (117 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 8), .pdd (29 / 2) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 5), .pdd (111 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 6), .pdd (159 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((6, 7), .pdd (209 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_m1_i0_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_mid1_thirteen_W_P (some B_mid0_thirteen_W_P) caps_13_w13_2 chain_13_P_m1_i0_r6 = true := by
  decide +kernel

def chain_13_P_m1_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 6001 / 20,
    cert := { m := 600, r := 1 / 10, t := 2 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [1 / 80, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000],
        ds := [39 / 62500, 491 / 200000, 149 / 40000, 2757 / 500000, 77 / 10000],
        B' := 6397 / 25,
        cert := { m := 511, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (89 / 50) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((1, 12), .dmax { m := 570, r := 0, t := 1 }),
        ((2, 9), .pdd (71 / 20) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((2, 10), .dmax { m := 570, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 570, r := 0, t := 1 }),
        ((3, 7), .pdd (32 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 8), .pdd (36 / 5) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 9), .dmax { m := 570, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 570, r := 0, t := 1 }),
        ((4, 6), .pdd (23 / 2) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 7), .pdd (133 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 8), .pdd (149 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 9), .dmax { m := 570, r := 0, t := 1 }),
        ((5, 5), .pdd (187 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 6), .pdd (223 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 7), .pdd (257 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((5, 8), .dmax { m := 570, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_m1_i0_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_mid1_thirteen_W_P (some B_mid0_thirteen_W_P) caps_13_w13_2 chain_13_P_m1_i0_r7 = true := by
  decide +kernel

def chain_13_P_m1_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [3 / 250, 111 / 4000, 33 / 800, 111 / 2000],
        ds := [23 / 40000, 2503 / 1000000, 149 / 40000, 2757 / 500000],
        B' := 529 / 2,
        cert := { m := 529, r := 0, t := 1 }
      },
      closures := [
        ((1, 11), .pdd (179 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((1, 12), .dmax { m := 570, r := 0, t := 1 }),
        ((2, 9), .pdd (349 / 100) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((2, 10), .dmax { m := 570, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 570, r := 0, t := 1 }),
        ((3, 7), .pdd (157 / 25) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 8), .pdd (177 / 25) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((3, 9), .dmax { m := 570, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 570, r := 0, t := 1 }),
        ((4, 6), .pdd (113 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 7), .pdd (13) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 8), .pdd (147 / 10) { m := 574, r := 0, t := 1 } 287 0 0 1),
        ((4, 9), .dmax { m := 570, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_m1_i0_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_mid1_thirteen_W_P (some B_mid0_thirteen_W_P) caps_13_w13_2 chain_13_P_m1_i0_r8 = true := by
  decide +kernel

private def Wlo_13_P_m1 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_13_P_m1 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 13 / 2

private def capsOf_13_P_m1 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_13_w13_2

private def chainOf_13_P_m1 (iv : Fin 1) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_13_P_m1_i0_r3
  | _, 1 => chain_13_P_m1_i0_r4
  | _, 2 => chain_13_P_m1_i0_r5
  | _, 3 => chain_13_P_m1_i0_r6
  | _, 4 => chain_13_P_m1_i0_r7
  | _, _ => chain_13_P_m1_i0_r8

private def ivList_13_P_m1 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_thirteen_W_P_m1
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_thirteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 13 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_thirteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_thirteen_W_P primes_thirteen_W_P
    277 0 0 1 modulus_thirteen_W_P primes_thirteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_thirteen_W_P.toFinset, q) = NQ_thirteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_thirteen_W_P_eq.symm)
  have hdvd : 360360 * NQ_thirteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_13_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 13) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_thirteen_W_P) (Q := primes_thirteen_W_P.toFinset) (facs := facsBase13)
    (tab := GcdShiftGen.dmaxTable 13) (Mn := StagedCellsLow.sharpM_13)
    (B_mid := B_mid1_thirteen_W_P) (B_prior := (some B_mid0_thirteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_13_ok hdvd GcdShiftGen.checkDmaxTable_13_ok sharpM_13_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_thirteen_W_P_m0 hprev hprime_divs v hv hprim)
    ivList_13_P_m1 Wlo_13_P_m1 Whi_13_P_m1 capsOf_13_P_m1 (fun _ => Fin 6) chainOf_13_P_m1
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_13_P_m1], by norm_num [Wlo_13_P_m1]; linarith, by norm_num [Whi_13_P_m1]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (3 : ℝ) ≤ rieszDelta 13 := by
      have h := LonelyRunner.rieszDelta_thirteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge3
      (n := 13) (r_hi := 8) (by omega) hδ
      scCap13 815730721 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap13 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap13 r a ≤ (chainOf_13_P_m1 iv ⟨r - 3, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap13 3 a ≤ 80 := scCap13_P_rowCap_3 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap13 4 a ≤ 1053 := scCap13_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap13 5 a ≤ 13609 := scCap13_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap13 6 a ≤ 153954 := scCap13_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap13 7 a ≤ 2464727 := scCap13_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap13 8 a ≤ 815730721 := scCap13_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_13_P_m1 iv ⟨r - 3, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 3, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 13) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_13_P_m1 iv ⟨5, by omega⟩).r = 8 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_13_P_m1 iv ⟨5, by omega⟩).Dcell = 815730721 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 8),
          ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_13_P_m1 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_13_P_m1_i0_r3 from rfl]; dsimp only [chain_13_P_m1_i0_r3]
        exact MultiRankShapeCert.schurW (by omega) (27279 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r3 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P_m1 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_13_P_m1_i0_r4 from rfl]; dsimp only [chain_13_P_m1_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (20417 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P_m1 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_13_P_m1_i0_r5 from rfl]; dsimp only [chain_13_P_m1_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P_m1 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_13_P_m1_i0_r6 from rfl]; dsimp only [chain_13_P_m1_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P_m1 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_13_P_m1_i0_r7 from rfl]; dsimp only [chain_13_P_m1_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P_m1 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_13_P_m1_i0_r8 from rfl]; dsimp only [chain_13_P_m1_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w13_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_P_m1, caps_13_w13_2] using hRle) (by simpa [capsOf_13_P_m1, caps_13_w13_2] using hcap_ne) s hs
      simpa [Whi_13_P_m1] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_13_P_m1_i0_r3_ok
      · exact chain_13_P_m1_i0_r4_ok
      · exact chain_13_P_m1_i0_r5_ok
      · exact chain_13_P_m1_i0_r6_ok
      · exact chain_13_P_m1_i0_r7_ok
      · exact chain_13_P_m1_i0_r8_ok

def B_mid2_thirteen_W_P : ℚ := 282

def caps_13_w2_1_pairs : List (ℕ × ℕ) :=
  [(7, 500), (111, 4000), (33, 800), (9, 160), (147, 2000), (371, 4000), (457, 4000), (557, 4000), (169, 1000), (103, 500), (1023, 4000), (0, 1)]
def caps_13_w2_1 : List ℚ := ratCapsToList caps_13_w2_1_pairs
theorem caps_13_w2_1_ok : checkRatCapsNatDyadic 13 2048 2 1 caps_13_w2_1_pairs = true := by
  decide +kernel

def chain_13_P_m2_i0_r0 : WIntervalChainRat := {
  r := 0,
  X := 338 / 401,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
    B' := 33981 / 100,
    cert := { m := 679, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 40555000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 250, 7 / 250, 93 / 2000, 131 / 2000, 151 / 2000, 181 / 2000, 213 / 2000, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 4551 / 10000000, 25597 / 10000000, 10949 / 2500000, 11679 / 2000000, 3893 / 500000, 51907 / 5000000, 138419 / 10000000, 207513 / 10000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 32263 / 100,
        cert := { m := 645, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (29 / 20) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 9), .pdd (187 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 10), .pdd (23 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 7), .pdd (232 / 125) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 8), .pdd (64 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 9), .pdd (331 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 6), .pdd (21 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 7), .pdd (321 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 8), .pdd (443 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 5), .pdd (127 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 6), .pdd (113 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 7), .pdd (69 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 5), .pdd (231 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 6), .pdd (823 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 4), .pdd (173 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 5), .pdd (8) { m := 570, r := 0, t := 1 } 285 0 0 1)
      ]
    },
    {
      lamPrev := 2885900000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 9 / 160, 147 / 2000, 181 / 2000, 457 / 4000, 63 / 500, 297 / 2000, 37 / 200, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 11919 / 2000000, 79461 / 10000000, 26487 / 2500000, 8829 / 625000, 2943 / 156250, 1962 / 78125, 486861 / 10000000, 687313 / 5000000, 2301357 / 5000000],
        B' := 7568 / 25,
        cert := { m := 605, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (39 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((2, 11), .pdd (44 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 8), .pdd (113 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 9), .pdd (67 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (127 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 7), .pdd (84 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 8), .pdd (104 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 9), .pdd (247 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 5), .pdd (321 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 6), .pdd (469 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 7), .pdd (31 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 8), .pdd (192 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 5), .pdd (289 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 6), .pdd (421 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 7), .pdd (111 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 4), .pdd (127 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 5), .pdd (869 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 6), .pdd (127 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 4), .pdd (243 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 5), .pdd (83 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((9, 3), .pdd (639 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((9, 4), .pdd (72 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((10, 3), .pdd (177 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1)
      ]
    },
    {
      lamPrev := 134790000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 557 / 4000, 169 / 1000, 103 / 500, 11 / 42, 3 / 7],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 29247 / 5000000, 44759 / 5000000, 127999 / 10000000, 89001 / 5000000, 126737 / 5000000, 18339 / 500000, 8671 / 156250, 1046219 / 10000000, 2301357 / 5000000],
        B' := 7182 / 25,
        cert := { m := 574, r := 14 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 9), .pdd (117 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((2, 10), .pdd (5 / 2) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 7), .pdd (223 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 8), .pdd (122 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 9), .pdd (263 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((6, 4), .pdd (183 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 5), .pdd (221 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 6), .pdd (128 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 7), .pdd (143 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 3), .pdd (333 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 4), .pdd (42) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 5), .pdd (253 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((9, 3), .pdd (217 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((9, 4), .pdd (547 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((10, 2), .pdd (153 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((10, 3), .pdd (248 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1)
      ]
    },
    {
      lamPrev := 12551000000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 557 / 4000, 169 / 1000, 103 / 500, 11 / 42, 3 / 7],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 5849 / 1000000, 8951 / 1000000, 12799 / 1000000, 89 / 5000, 25347 / 1000000, 18339 / 500000, 27747 / 500000, 104621 / 1000000, 460271 / 1000000],
        B' := 5627 / 20,
        cert := { m := 562, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 10), .pdd (7 / 4) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((1, 11), .pdd (44 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((1, 12), .dmax { m := 564, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_m2_i0_r0_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_mid2_thirteen_W_P (some B_mid1_thirteen_W_P) caps_13_w2_1 chain_13_P_m2_i0_r0 = true := by
  decide +kernel

def chain_13_P_m2_i1_r3 : WIntervalChainRat := {
  r := 3,
  X := 2704000 / 22193,
  Dcell := 80,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 33649 / 100,
    cert := { m := 672, r := 49 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 13466000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 11 / 400, 1 / 25, 57 / 1000, 67 / 1000, 181 / 2000, 2 / 21, 9 / 70],
        ds := [1207 / 10000000, 223 / 500000, 12289 / 5000000, 16873 / 5000000, 46097 / 10000000, 61463 / 10000000, 81951 / 10000000, 27317 / 2500000, 149191 / 5000000],
        B' := 32519 / 100,
        cert := { m := 650, r := 19 / 50, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (81 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 10), .pdd (107 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 7), .pdd (93 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 8), .pdd (263 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 9), .pdd (347 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 6), .pdd (21 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 7), .pdd (83 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 8), .pdd (47 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 6), .pdd (91 / 20) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 7), .pdd (359 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 5), .pdd (86 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 6), .pdd (161 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1)
      ]
    },
    {
      lamPrev := 2366900000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 4 / 125, 101 / 2000, 67 / 1000, 351 / 4000, 93 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 16787 / 5000000, 22383 / 5000000, 7461 / 1250000, 15917 / 2000000, 53057 / 5000000, 70743 / 5000000, 23581 / 1250000],
        B' := 31557 / 100,
        cert := { m := 631, r := 7 / 50, t := 2 }
      },
      closures := [
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 8), .pdd (43 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 9), .pdd (107 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 10), .pdd (271 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 7), .pdd (59 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 8), .pdd (311 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 9), .pdd (97 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 6), .pdd (153 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 7), .pdd (22 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 8), .pdd (581 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 5), .pdd (76 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 6), .pdd (499 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 7), .pdd (717 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 4), .pdd (87 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 5), .pdd (71 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 6), .pdd (58 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 4), .pdd (201 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 5), .pdd (821 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1)
      ]
    },
    {
      lamPrev := 539020000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 73 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 57469 / 10000000, 38313 / 5000000, 102169 / 10000000, 68113 / 5000000, 36327 / 2000000, 12109 / 500000],
        B' := 29887 / 100,
        cert := { m := 597, r := 37 / 50, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (163 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 8), .pdd (221 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 9), .pdd (263 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (63 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 7), .pdd (167 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 8), .pdd (104 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 9), .pdd (247 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 5), .pdd (333 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 6), .pdd (122 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 7), .pdd (647 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 8), .pdd (161 / 20) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 4), .pdd (573 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 5), .pdd (247 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 6), .pdd (29 / 2) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((9, 3), .pdd (319 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((9, 4), .pdd (73 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1)
      ]
    },
    {
      lamPrev := 41303000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000, 53207 / 2500000, 311981 / 10000000],
        B' := 28689 / 100,
        cert := { m := 573, r := 39 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 9), .pdd (203 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((2, 10), .pdd (58 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 7), .pdd (371 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 8), .pdd (104 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 9), .pdd (114 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((8, 3), .pdd (53 / 2) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 4), .pdd (373 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 5), .pdd (48) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((9, 3), .pdd (179 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((9, 4), .pdd (503 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1)
      ]
    },
    {
      lamPrev := 6532200000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000, 15599 / 500000],
        B' := 28127 / 100,
        cert := { m := 562, r := 27 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (8 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((1, 12), .dmax { m := 564, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_m2_i1_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_mid2_thirteen_W_P (some B_mid1_thirteen_W_P) caps_13_w13_2 chain_13_P_m2_i1_r3 = true := by
  decide +kernel

def chain_13_P_m2_i1_r4 : WIntervalChainRat := {
  r := 4,
  X := 7909200 / 2681,
  Dcell := 1053,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 16719 / 50,
    cert := { m := 668, r := 19 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 11 / 250, 31 / 500, 143 / 2000, 181 / 2000, 203 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 19741 / 5000000, 52643 / 10000000, 70191 / 10000000, 23397 / 2500000, 24957 / 2000000],
        B' := 7918 / 25,
        cert := { m := 633, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (159 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 9), .pdd (49 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 10), .pdd (257 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 7), .pdd (9271 / 5000) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 8), .pdd (269 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 9), .pdd (15 / 4) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 6), .pdd (53 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 7), .pdd (327 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 8), .pdd (19 / 4) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 5), .pdd (51 / 20) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 6), .pdd (463 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 7), .pdd (143 / 20) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 5), .pdd (207 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 6), .pdd (751 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 4), .pdd (69 / 20) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 5), .pdd (41 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1)
      ]
    },
    {
      lamPrev := 349890000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 60021 / 10000000, 20007 / 2500000, 21341 / 2000000, 71137 / 5000000, 189699 / 10000000],
        B' := 29399 / 100,
        cert := { m := 587, r := 49 / 50, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (89 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 8), .pdd (56 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 9), .pdd (143 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (243 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 7), .pdd (81 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 8), .pdd (421 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 9), .pdd (269 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 5), .pdd (159 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 6), .pdd (47 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 7), .pdd (627 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 8), .pdd (204 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 5), .pdd (571 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 6), .pdd (843 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 7), .pdd (56 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 4), .pdd (271 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 5), .pdd (189 / 20) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 6), .pdd (14) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 4), .pdd (221 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 5), .pdd (77 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1)
      ]
    },
    {
      lamPrev := 10596000000000000000000,
      nextRow := {
        Rs := [13 / 1000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000],
        ds := [27 / 40000, 601 / 250000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000],
        B' := 1399 / 5,
        cert := { m := 559, r := 3 / 5, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (29 / 20) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((1, 12), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 9), .pdd (279 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((2, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 7), .pdd (243 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 8), .pdd (549 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((8, 3), .pdd (499 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 4), .pdd (299 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((8, 5), .pdd (70) { m := 570, r := 0, t := 1 } 285 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_m2_i1_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_mid2_thirteen_W_P (some B_mid1_thirteen_W_P) caps_13_w13_2 chain_13_P_m2_i1_r4 = true := by
  decide +kernel

def chain_13_P_m2_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 3271 / 10,
    cert := { m := 654, r := 1 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 17 / 1000, 7 / 200, 101 / 2000, 67 / 1000, 351 / 4000, 181 / 2000],
        ds := [1207 / 10000000, 10351 / 10000000, 16387 / 5000000, 43699 / 10000000, 29133 / 5000000, 77689 / 10000000, 51793 / 5000000],
        B' := 14989 / 50,
        cert := { m := 599, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (38 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 8), .pdd (43 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 9), .pdd (57 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 7), .pdd (121 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 8), .pdd (343 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 9), .pdd (91 / 20) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 6), .pdd (143 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 7), .pdd (451 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 8), .pdd (641 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 5), .pdd (67 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 6), .pdd (233 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 7), .pdd (147 / 20) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 5), .pdd (67 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 6), .pdd (58 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1)
      ]
    },
    {
      lamPrev := 16221000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000],
        ds := [3609 / 10000000, 27189 / 10000000, 4657 / 1250000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000],
        B' := 27769 / 100,
        cert := { m := 555, r := 19 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (147 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((1, 12), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 9), .pdd (247 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((2, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 7), .pdd (4) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 8), .pdd (479 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 9), .pdd (111 / 20) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (661 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 7), .pdd (83 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 8), .pdd (497 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((5, 5), .pdd (101 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 6), .pdd (64 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 7), .pdd (161 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 8), .dmax { m := 564, r := 0, t := 1 }),
        ((7, 4), .pdd (23) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 5), .pdd (301 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((7, 6), .pdd (38) { m := 570, r := 0, t := 1 } 285 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_m2_i1_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_mid2_thirteen_W_P (some B_mid1_thirteen_W_P) caps_13_w13_2 chain_13_P_m2_i1_r5 = true := by
  decide +kernel

def chain_13_P_m2_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 51 / 2000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000],
        ds := [1207 / 10000000, 24799 / 10000000, 10413 / 2500000, 55537 / 10000000, 19251 / 2500000, 107769 / 10000000],
        B' := 27509 / 100,
        cert := { m := 550, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (8 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((2, 10), .pdd (19 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 7), .pdd (211 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 8), .pdd (137 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 9), .pdd (169 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (157 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 7), .pdd (219 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 8), .pdd (569 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((5, 5), .pdd (97 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 6), .pdd (152 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 7), .pdd (849 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 8), .pdd (11) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 5), .pdd (174 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 6), .pdd (109 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((6, 7), .pdd (76 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_m2_i1_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_mid2_thirteen_W_P (some B_mid1_thirteen_W_P) caps_13_w13_2 chain_13_P_m2_i1_r6 = true := by
  decide +kernel

def chain_13_P_m2_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 6001 / 20,
    cert := { m := 600, r := 1 / 10, t := 2 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [13 / 1000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000],
        ds := [27 / 40000, 601 / 250000, 149 / 40000, 2757 / 500000, 77 / 10000],
        B' := 25551 / 100,
        cert := { m := 511, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (29 / 20) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((1, 12), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 9), .pdd (279 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((2, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 7), .pdd (233 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 8), .pdd (137 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (791 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 7), .pdd (242 / 25) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 8), .pdd (57 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((5, 5), .pdd (59 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 6), .pdd (153 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 7), .pdd (187 / 10) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((5, 8), .dmax { m := 564, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_m2_i1_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_mid2_thirteen_W_P (some B_mid1_thirteen_W_P) caps_13_w13_2 chain_13_P_m2_i1_r7 = true := by
  decide +kernel

def chain_13_P_m2_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 80, 111 / 4000, 33 / 800, 111 / 2000],
        ds := [39 / 62500, 491 / 200000, 149 / 40000, 2757 / 500000],
        B' := 26409 / 100,
        cert := { m := 528, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (29 / 20) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((1, 12), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 9), .pdd (11 / 4) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((2, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 7), .pdd (229 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 8), .pdd (539 / 100) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((3, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (387 / 50) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 7), .pdd (19 / 2) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 8), .pdd (56 / 5) { m := 570, r := 0, t := 1 } 285 0 0 1),
        ((4, 9), .dmax { m := 564, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_m2_i1_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_mid2_thirteen_W_P (some B_mid1_thirteen_W_P) caps_13_w13_2 chain_13_P_m2_i1_r8 = true := by
  decide +kernel

private def Wlo_13_P_m2 (iv : Fin 2) : ℚ := match iv.1 with | 0 => 1 / 2 | _ => 2
private def Whi_13_P_m2 (iv : Fin 2) : ℚ := match iv.1 with | 0 => 2 | _ => 13 / 2
private def capsOf_13_P_m2 (iv : Fin 2) : List ℚ := match iv.1 with | 0 => caps_13_w2_1 | _ => caps_13_w13_2
private abbrev Cell_13_P_m2 (iv : Fin 2) : Type := match iv.1 with | 0 => Unit | _ => Fin 6
private def chainOf_13_P_m2 (iv : Fin 2) : Cell_13_P_m2 iv → WIntervalChainRat :=
  match iv with
  | ⟨0, _⟩ => fun _ => chain_13_P_m2_i0_r0
  | ⟨1, _⟩ => fun c => match c.1 with
      | 0 => chain_13_P_m2_i1_r3
      | 1 => chain_13_P_m2_i1_r4
      | 2 => chain_13_P_m2_i1_r5
      | 3 => chain_13_P_m2_i1_r6
      | 4 => chain_13_P_m2_i1_r7
      | _ => chain_13_P_m2_i1_r8
private def ivList_13_P_m2 : List (Fin 2) := List.finRange 2

private theorem log_speedProd_lt_thirteen_W_P_m2
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_thirteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 13 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_thirteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_thirteen_W_P primes_thirteen_W_P
    277 0 0 1 modulus_thirteen_W_P primes_thirteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_thirteen_W_P.toFinset, q) = NQ_thirteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_thirteen_W_P_eq.symm)
  have hdvd : 360360 * NQ_thirteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_13_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 13) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_thirteen_W_P) (Q := primes_thirteen_W_P.toFinset) (facs := facsBase13)
    (tab := GcdShiftGen.dmaxTable 13) (Mn := StagedCellsLow.sharpM_13)
    (B_mid := B_mid2_thirteen_W_P) (B_prior := (some B_mid1_thirteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_13_ok hdvd GcdShiftGen.checkDmaxTable_13_ok sharpM_13_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_thirteen_W_P_m1 hprev hprime_divs v hv hprim)
    ivList_13_P_m2 Wlo_13_P_m2 Whi_13_P_m2 capsOf_13_P_m2 Cell_13_P_m2 chainOf_13_P_m2
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (2 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_13_P_m2], by norm_num [Wlo_13_P_m2]; linarith, by norm_num [Whi_13_P_m2]; linarith⟩
    · push Not at h0
      exact ⟨⟨1, by omega⟩, by simp [ivList_13_P_m2], by norm_num [Wlo_13_P_m2]; linarith, by norm_num [Whi_13_P_m2]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · exact ⟨rfl, rfl⟩
    · rcases c with ⟨ck, hck⟩; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · dsimp only [Cell_13_P_m2, chainOf_13_P_m2, chain_13_P_m2_i0_r0]
      refine ⟨(), fun k => Fin.elim0 k, linearIndependent_empty_type, fun k => Fin.elim0 k, ?_⟩
      exact le_of_eq (Matrix.det_fin_zero.trans Nat.cast_one.symm)
    · have hδ : (3 : ℝ) ≤ rieszDelta 13 := by
        have h := LonelyRunner.rieszDelta_thirteen_ge; push_cast at h; linarith
      have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge3 (n := 13) (r_hi := 8) (by omega) hδ
        scCap13 815730721 (by decide) hprev hv
        (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
          obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap13 hr_lo (by omega) hra ha hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
          exact ⟨b, hb_li, hb_v, hb_det⟩)
      rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
      · have hrcap : scCap13 r a ≤ (chainOf_13_P_m2 ⟨1, hiv⟩ ⟨r - 3, by omega⟩).Dcell := by
          interval_cases r
          · exact scCap13_P_rowCap_3 a hra ha_le
          · exact scCap13_P_rowCap_4 a hra ha_le
          · exact scCap13_P_rowCap_5 a hra ha_le
          · exact scCap13_P_rowCap_6 a hra ha_le
          · exact scCap13_P_rowCap_7 a hra ha_le
          · exact scCap13_P_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_13_P_m2 ⟨1, hiv⟩ ⟨r - 3, by omega⟩).r = r := by interval_cases r <;> rfl
        refine ⟨⟨r - 3, by omega⟩, fun k => h (Fin.cast hr_eq k), hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq), fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        have hM : ∀ {r' : ℕ} (heq : r' = r), ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) * (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det = ((Matrix.of fun (k : Fin r) (s : Fin 13) => (h k s : ℝ)) * (Matrix.of fun (k : Fin r) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
      · have hr_eq : (chainOf_13_P_m2 ⟨1, hiv⟩ ⟨5, by omega⟩).r = 8 := rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k), hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq), fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        have hM : ∀ {r' : ℕ} (heq : r' = 8), ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) * (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det = ((Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ)) * (Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · dsimp only [chainOf_13_P_m2, chain_13_P_m2_i0_r0]
      exact MultiRankShapeCert.r0 rfl rfl (802) (by norm_num) (by norm_num) (fun v' hv' k₀ hmax _ => h0_shape_thirteen_802 v' hv' k₀ hmax)
    · rcases c with ⟨ck, hck⟩
      interval_cases ck
      · rw [show chainOf_13_P_m2 ⟨1, hiv⟩ ⟨0, hck⟩ = chain_13_P_m2_i1_r3 from rfl]; dsimp only [chain_13_P_m2_i1_r3]
        exact MultiRankShapeCert.directW (by omega) (22193 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r3_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P_m2 ⟨1, hiv⟩ ⟨1, hck⟩ = chain_13_P_m2_i1_r4 from rfl]; dsimp only [chain_13_P_m2_i1_r4]
        exact MultiRankShapeCert.schurW (by omega) (24129 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_13_r4_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P_m2 ⟨1, hiv⟩ ⟨2, hck⟩ = chain_13_P_m2_i1_r5 from rfl]; dsimp only [chain_13_P_m2_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P_m2 ⟨1, hiv⟩ ⟨3, hck⟩ = chain_13_P_m2_i1_r6 from rfl]; dsimp only [chain_13_P_m2_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P_m2 ⟨1, hiv⟩ ⟨4, hck⟩ = chain_13_P_m2_i1_r7 from rfl]; dsimp only [chain_13_P_m2_i1_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P_m2 ⟨1, hiv⟩ ⟨5, hck⟩ = chain_13_P_m2_i1_r8 from rfl]; dsimp only [chain_13_P_m2_i1_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w2_1_ok j hj1 hjle R hR0 (by simpa [capsOf_13_P_m2, caps_13_w2_1] using hRle) (by simpa [capsOf_13_P_m2, caps_13_w2_1] using hcap_ne) s hs
      simpa [Whi_13_P_m2] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w13_2_ok j hj1 hjle R hR0 (by simpa [capsOf_13_P_m2, caps_13_w13_2] using hRle) (by simpa [capsOf_13_P_m2, caps_13_w13_2] using hcap_ne) s hs
      simpa [Whi_13_P_m2] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · exact chain_13_P_m2_i0_r0_ok
    · rcases c with ⟨ck, hck⟩
      interval_cases ck
      · exact chain_13_P_m2_i1_r3_ok
      · exact chain_13_P_m2_i1_r4_ok
      · exact chain_13_P_m2_i1_r5_ok
      · exact chain_13_P_m2_i1_r6_ok
      · exact chain_13_P_m2_i1_r7_ok
      · exact chain_13_P_m2_i1_r8_ok

def caps_13_w5_4_pairs : List (ℕ × ℕ) :=
  [(7, 500), (111, 4000), (167, 4000), (233, 4000), (61, 800), (77, 800), (19, 160), (579, 4000), (22, 125), (429, 2000), (1063, 4000), (0, 1)]
def caps_13_w5_4 : List ℚ := ratCapsToList caps_13_w5_4_pairs
theorem caps_13_w5_4_ok : checkRatCapsNatDyadic 13 2048 5 4 caps_13_w5_4_pairs = true := by
  decide +kernel

def chain_13_P_i0_r3 : WIntervalChainRat := {
  r := 3,
  X := 5408000 / 27279,
  Dcell := 80,
  W_lo := 1 / 2,
  W_hi := 5 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 6793 / 20,
    cert := { m := 679, r := 3 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 13466000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 250, 7 / 250, 81 / 2000, 29 / 500, 67 / 1000, 181 / 2000, 193 / 2000, 9 / 70],
        ds := [1207 / 10000000, 4551 / 10000000, 25597 / 10000000, 17123 / 5000000, 23671 / 5000000, 63123 / 10000000, 21041 / 2500000, 112219 / 10000000, 57741 / 2000000],
        B' := 16369 / 50,
        cert := { m := 654, r := 19 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (537 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (43 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (119 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (29 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (303 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (129 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (447 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (183 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2038900000000000000000000,
      nextRow := {
        Rs := [1 / 182, 29 / 2000, 17 / 500, 101 / 2000, 67 / 1000, 181 / 2000, 1 / 10, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7201 / 10000000, 8379 / 2500000, 44689 / 10000000, 29793 / 5000000, 79449 / 10000000, 26483 / 2500000, 141243 / 10000000, 7533 / 400000],
        B' := 31771 / 100,
        cert := { m := 635, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (28 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (29 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (191 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (54 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (46 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (287 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (403 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (439 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (293 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 460690000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 77 / 2000, 233 / 4000, 61 / 800, 191 / 2000, 19 / 160, 63 / 500, 4 / 25],
        ds := [1207 / 10000000, 1479 / 1000000, 8657 / 2000000, 29853 / 5000000, 9951 / 1250000, 21229 / 2000000, 141527 / 10000000, 188703 / 10000000, 388921 / 10000000],
        B' := 7431 / 25,
        cert := { m := 594, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (151 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (149 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (47 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 6), .pdd (71 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (51 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (27 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (67 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (39 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (129 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (371 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (49 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (267 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (221 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (159 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (39 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (409 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (169 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (143 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (24 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 19758000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 111 / 4000, 167 / 4000, 233 / 4000, 61 / 800, 77 / 800, 19 / 160, 579 / 4000, 22 / 125],
        ds := [3609 / 10000000, 27189 / 10000000, 9729 / 2500000, 65993 / 10000000, 9683 / 1000000, 68993 / 5000000, 4837 / 250000, 68503 / 2500000, 400897 / 10000000],
        B' := 11143 / 40,
        cert := { m := 557, r := 3 / 20, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (199 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (289 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (84 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (189 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((6, 4), .pdd (15 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (11) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (143 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (87 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 3), .pdd (903 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (167 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (122 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (58 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (213 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1117900000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 167 / 4000, 233 / 4000, 61 / 800, 77 / 800, 19 / 160, 579 / 4000, 22 / 125],
        ds := [783 / 1000000, 287 / 125000, 3891 / 1000000, 6599 / 1000000, 9683 / 1000000, 6899 / 500000, 4837 / 250000, 27401 / 1000000, 40089 / 1000000],
        B' := 6866 / 25,
        cert := { m := 549, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (27 / 25) { m := 557, r := 0, t := 1 } 279 0 0 1),
        ((1, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i0_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w5_4 chain_13_P_i0_r3 = true := by
  decide +kernel

def chain_13_P_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 71182800 / 20417,
  Dcell := 1053,
  W_lo := 1 / 2,
  W_hi := 5 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 16773 / 50,
    cert := { m := 670, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 89 / 2000, 127 / 2000, 147 / 2000, 181 / 2000, 209 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000],
        B' := 7894 / 25,
        cert := { m := 631, r := 13 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (119 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (57 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (257 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (1153 / 1000) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (39 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (6 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (21 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (103 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (427 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (32 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (94 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 255470000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 79 / 2000, 233 / 4000, 61 / 800, 77 / 800, 19 / 160, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 44671 / 10000000, 29781 / 5000000, 9927 / 1250000, 105889 / 10000000, 70593 / 5000000, 23531 / 1250000],
        B' := 58929 / 200,
        cert := { m := 589, r := 29 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (69 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (9 / 8) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (29 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (52 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (143 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (379 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (8 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (66 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (379 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (26 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (13 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (27 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (89 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (319 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (101 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (421 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (173 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (177 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 9919300000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 167 / 4000, 233 / 4000, 61 / 800, 77 / 800, 19 / 160, 579 / 4000],
        ds := [91 / 125000, 2351 / 1000000, 3891 / 1000000, 6599 / 1000000, 9683 / 1000000, 6899 / 500000, 4837 / 250000, 27401 / 1000000],
        B' := 54537 / 200,
        cert := { m := 545, r := 37 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (99 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (23 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (61 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (367 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (439 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (51 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (183 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (263 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i0_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w5_4 chain_13_P_i0_r4 = true := by
  decide +kernel

def chain_13_P_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 1 / 2,
  W_hi := 5 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 65419 / 200,
    cert := { m := 654, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 17 / 1000, 9 / 250, 101 / 2000, 67 / 1000, 181 / 2000, 181 / 2000],
        ds := [1207 / 10000000, 10351 / 10000000, 16387 / 5000000, 43699 / 10000000, 29133 / 5000000, 77689 / 10000000, 51793 / 5000000],
        B' := 11991 / 40,
        cert := { m := 599, r := 11 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (3 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (57 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (163 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (17 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (5 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (333 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 16221000000000000000000,
      nextRow := {
        Rs := [1 / 100, 111 / 4000, 167 / 4000, 233 / 4000, 61 / 800, 77 / 800, 19 / 160],
        ds := [3999 / 10000000, 26799 / 10000000, 9729 / 2500000, 65993 / 10000000, 9683 / 1000000, 68993 / 5000000, 4837 / 250000],
        B' := 54183 / 200,
        cert := { m := 541, r := 83 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (173 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (123 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (157 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (191 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (351 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (241 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (617 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (221 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (319 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (877 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (23 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (149 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (107 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (74 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (717 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (58 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (167 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i0_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w5_4 chain_13_P_i0_r5 = true := by
  decide +kernel

def chain_13_P_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 1 / 2,
  W_hi := 5 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 13 / 500, 167 / 4000, 233 / 4000, 61 / 800, 47 / 500],
        ds := [1207 / 10000000, 25829 / 10000000, 21339 / 5000000, 65993 / 10000000, 93297 / 10000000, 124397 / 10000000],
        B' := 54273 / 200,
        cert := { m := 542, r := 73 / 100, t := 6 }
      },
      closures := [
        ((2, 9), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (34 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (13 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (9 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (167 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (51 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (353 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (457 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (169 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (303 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (463 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (641 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (32 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (3) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (134 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (819 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i0_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w5_4 chain_13_P_i0_r6 = true := by
  decide +kernel

def chain_13_P_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 1 / 2,
  W_hi := 5 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [13 / 1000, 111 / 4000, 167 / 4000, 233 / 4000, 61 / 800],
        ds := [27 / 40000, 601 / 250000, 3891 / 1000000, 6599 / 1000000, 9683 / 1000000],
        B' := 50513 / 200,
        cert := { m := 505, r := 13 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (97 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (227 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (143 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (359 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (431 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (21 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (281 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (141 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (513 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (763 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (51 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (64 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i0_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w5_4 chain_13_P_i0_r7 = true := by
  decide +kernel

def chain_13_P_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 1 / 2,
  W_hi := 5 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 80, 111 / 4000, 167 / 4000, 233 / 4000],
        ds := [39 / 62500, 491 / 200000, 3891 / 1000000, 6599 / 1000000],
        B' := 6566 / 25,
        cert := { m := 525, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (48 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (353 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (17 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (411 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (138 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (347 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i0_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w5_4 chain_13_P_i0_r8 = true := by
  decide +kernel

def caps_13_w23_16_pairs : List (ℕ × ℕ) :=
  [(7, 500), (111, 4000), (83, 2000), (23, 400), (151, 2000), (381, 4000), (47, 400), (573, 4000), (139, 800), (53, 250), (1051, 4000), (0, 1)]
def caps_13_w23_16 : List ℚ := ratCapsToList caps_13_w23_16_pairs
theorem caps_13_w23_16_ok : checkRatCapsNatDyadic 13 2048 23 16 caps_13_w23_16_pairs = true := by
  decide +kernel

def chain_13_P_i1_r3 : WIntervalChainRat := {
  r := 3,
  X := 5408000 / 27279,
  Dcell := 80,
  W_lo := 5 / 4,
  W_hi := 23 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 6793 / 20,
    cert := { m := 679, r := 3 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 13466000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 250, 7 / 250, 81 / 2000, 29 / 500, 67 / 1000, 181 / 2000, 193 / 2000, 9 / 70],
        ds := [1207 / 10000000, 4551 / 10000000, 25597 / 10000000, 17123 / 5000000, 23671 / 5000000, 63123 / 10000000, 21041 / 2500000, 112219 / 10000000, 57741 / 2000000],
        B' := 16369 / 50,
        cert := { m := 654, r := 19 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (537 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (43 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (119 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (29 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (303 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (129 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (447 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (183 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2038900000000000000000000,
      nextRow := {
        Rs := [1 / 182, 29 / 2000, 17 / 500, 101 / 2000, 67 / 1000, 181 / 2000, 1 / 10, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7201 / 10000000, 8379 / 2500000, 44689 / 10000000, 29793 / 5000000, 79449 / 10000000, 26483 / 2500000, 141243 / 10000000, 7533 / 400000],
        B' := 31771 / 100,
        cert := { m := 635, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (28 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (29 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (191 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (54 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (46 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (287 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (403 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (439 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (293 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 460690000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 77 / 2000, 23 / 400, 151 / 2000, 381 / 4000, 47 / 400, 63 / 500, 4 / 25],
        ds := [1207 / 10000000, 1479 / 1000000, 8657 / 2000000, 29853 / 5000000, 9951 / 1250000, 21229 / 2000000, 141527 / 10000000, 188703 / 10000000, 388921 / 10000000],
        B' := 7431 / 25,
        cert := { m := 594, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (151 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (149 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (47 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 6), .pdd (29 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (52 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (137 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (341 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (159 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (131 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (189 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (499 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (32 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (67 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (111 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (639 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (21 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (347 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (143 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (24 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 19758000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 111 / 4000, 83 / 2000, 23 / 400, 151 / 2000, 381 / 4000, 47 / 400, 573 / 4000, 139 / 800],
        ds := [3609 / 10000000, 27189 / 10000000, 38083 / 10000000, 63353 / 10000000, 383 / 40000, 134879 / 10000000, 11833 / 625000, 53709 / 2000000, 386701 / 10000000],
        B' := 55941 / 200,
        cert := { m := 559, r := 41 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (199 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (291 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (169 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (381 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (93 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (86 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (126 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (12) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (111 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1330900000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 83 / 2000, 23 / 400, 151 / 2000, 381 / 4000, 47 / 400, 573 / 4000, 139 / 800],
        ds := [783 / 1000000, 287 / 125000, 119 / 31250, 1267 / 200000, 383 / 40000, 13487 / 1000000, 4733 / 250000, 13427 / 500000, 3867 / 100000],
        B' := 11031 / 40,
        cert := { m := 551, r := 11 / 20, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (59 / 50) { m := 559, r := 0, t := 1 } 280 0 0 1),
        ((1, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i1_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w23_16 chain_13_P_i1_r3 = true := by
  decide +kernel

def chain_13_P_i1_r4 : WIntervalChainRat := {
  r := 4,
  X := 71182800 / 20417,
  Dcell := 1053,
  W_lo := 5 / 4,
  W_hi := 23 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 16773 / 50,
    cert := { m := 670, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 89 / 2000, 127 / 2000, 147 / 2000, 181 / 2000, 209 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000],
        B' := 7894 / 25,
        cert := { m := 631, r := 13 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (119 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (57 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (257 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (1153 / 1000) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (39 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (6 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (21 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (103 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (427 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (32 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (94 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 255470000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 79 / 2000, 23 / 400, 151 / 2000, 381 / 4000, 47 / 400, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 44671 / 10000000, 29781 / 5000000, 9927 / 1250000, 105889 / 10000000, 70593 / 5000000, 23531 / 1250000],
        B' := 58929 / 200,
        cert := { m := 589, r := 29 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (69 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (9 / 8) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (37 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (53 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (291 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (193 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (163 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (269 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (193 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (529 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (33 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (69 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (227 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (163 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (207 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (108 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (711 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (177 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 9919300000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 83 / 2000, 23 / 400, 151 / 2000, 381 / 4000, 47 / 400, 573 / 4000],
        ds := [91 / 125000, 2351 / 1000000, 119 / 31250, 1267 / 200000, 383 / 40000, 13487 / 1000000, 4733 / 250000, 13427 / 500000],
        B' := 54717 / 200,
        cert := { m := 547, r := 17 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (99 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (23 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (307 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (369 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (221 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (21 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (94 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (271 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i1_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w23_16 chain_13_P_i1_r4 = true := by
  decide +kernel

def chain_13_P_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 5 / 4,
  W_hi := 23 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 65419 / 200,
    cert := { m := 654, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 17 / 1000, 9 / 250, 101 / 2000, 67 / 1000, 181 / 2000, 181 / 2000],
        ds := [1207 / 10000000, 10351 / 10000000, 16387 / 5000000, 43699 / 10000000, 29133 / 5000000, 77689 / 10000000, 51793 / 5000000],
        B' := 11991 / 40,
        cert := { m := 599, r := 11 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (3 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (57 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (163 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (17 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (5 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (333 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 16221000000000000000000,
      nextRow := {
        Rs := [1 / 100, 111 / 4000, 83 / 2000, 23 / 400, 151 / 2000, 381 / 4000, 47 / 400],
        ds := [3999 / 10000000, 26799 / 10000000, 38083 / 10000000, 63353 / 10000000, 383 / 40000, 134879 / 10000000, 11833 / 625000],
        B' := 6792 / 25,
        cert := { m := 543, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (173 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (247 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (79 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (77 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (357 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (491 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (157 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (9 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (649 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (223 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (57 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (47 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (761 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (11) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (151 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (147 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (119 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (86 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i1_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w23_16 chain_13_P_i1_r5 = true := by
  decide +kernel

def chain_13_P_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 5 / 4,
  W_hi := 23 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 13 / 500, 83 / 2000, 23 / 400, 151 / 2000, 47 / 500],
        ds := [1207 / 10000000, 25829 / 10000000, 8369 / 2000000, 63353 / 10000000, 18957 / 2000000, 126381 / 10000000],
        B' := 54311 / 200,
        cert := { m := 543, r := 11 / 100, t := 2 }
      },
      closures := [
        ((2, 9), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (34 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (131 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (181 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (117 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (17 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (259 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (359 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (233 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (43 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (77 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (471 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (163 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (32 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (3) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (134 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (819 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i1_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w23_16 chain_13_P_i1_r6 = true := by
  decide +kernel

def chain_13_P_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 5 / 4,
  W_hi := 23 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [13 / 1000, 111 / 4000, 83 / 2000, 23 / 400, 151 / 2000],
        ds := [27 / 40000, 601 / 250000, 119 / 31250, 1267 / 200000, 383 / 40000],
        B' := 50609 / 200,
        cert := { m := 506, r := 9 / 100, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (97 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (227 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (72 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (361 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (217 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (107 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (573 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (359 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (261 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (777 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (52 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (13) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i1_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w23_16 chain_13_P_i1_r7 = true := by
  decide +kernel

def chain_13_P_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 5 / 4,
  W_hi := 23 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 80, 111 / 4000, 83 / 2000, 23 / 400],
        ds := [39 / 62500, 491 / 200000, 119 / 31250, 1267 / 200000],
        B' := 52609 / 200,
        cert := { m := 526, r := 9 / 100, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (48 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (283 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (71 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (107 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (209 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (281 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (707 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i1_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w23_16 chain_13_P_i1_r8 = true := by
  decide +kernel

def caps_13_w13_8_pairs : List (ℕ × ℕ) :=
  [(7, 500), (111, 4000), (83, 2000), (57, 1000), (299, 4000), (377, 4000), (93, 800), (567, 4000), (43, 250), (839, 4000), (13, 50), (0, 1)]
def caps_13_w13_8 : List ℚ := ratCapsToList caps_13_w13_8_pairs
theorem caps_13_w13_8_ok : checkRatCapsNatDyadic 13 2048 13 8 caps_13_w13_8_pairs = true := by
  decide +kernel

def chain_13_P_i2_r3 : WIntervalChainRat := {
  r := 3,
  X := 5408000 / 28417,
  Dcell := 80,
  W_lo := 23 / 16,
  W_hi := 13 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 67877 / 200,
    cert := { m := 678, r := 77 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 13466000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 250, 7 / 250, 81 / 2000, 29 / 500, 67 / 1000, 181 / 2000, 193 / 2000, 9 / 70],
        ds := [1207 / 10000000, 4551 / 10000000, 25597 / 10000000, 17123 / 5000000, 23671 / 5000000, 63123 / 10000000, 21041 / 2500000, 112219 / 10000000, 57741 / 2000000],
        B' := 65423 / 200,
        cert := { m := 654, r := 23 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (537 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (43 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (119 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (29 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (303 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (129 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (447 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (183 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2038900000000000000000000,
      nextRow := {
        Rs := [1 / 182, 29 / 2000, 17 / 500, 101 / 2000, 67 / 1000, 181 / 2000, 1 / 10, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7201 / 10000000, 8379 / 2500000, 44689 / 10000000, 29793 / 5000000, 79449 / 10000000, 26483 / 2500000, 141243 / 10000000, 7533 / 400000],
        B' := 63489 / 200,
        cert := { m := 634, r := 89 / 100, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (28 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (29 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (191 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (54 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (46 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (287 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (403 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (439 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (293 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 460690000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 77 / 2000, 57 / 1000, 299 / 4000, 377 / 4000, 93 / 800, 63 / 500, 4 / 25],
        ds := [1207 / 10000000, 1479 / 1000000, 8657 / 2000000, 29853 / 5000000, 9951 / 1250000, 21229 / 2000000, 141527 / 10000000, 188703 / 10000000, 388921 / 10000000],
        B' := 11879 / 40,
        cert := { m := 593, r := 19 / 20, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (151 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (149 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (47 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 6), .pdd (73 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (211 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (139 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (173 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (81 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (267 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (77 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (507 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (131 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (137 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (227 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (327 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (431 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (713 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (143 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (24 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 19758000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 111 / 4000, 83 / 2000, 57 / 1000, 299 / 4000, 377 / 4000, 93 / 800, 567 / 4000, 43 / 250],
        ds := [3609 / 10000000, 27189 / 10000000, 38083 / 10000000, 61063 / 10000000, 93533 / 10000000, 65903 / 5000000, 185221 / 10000000, 263133 / 10000000, 379599 / 10000000],
        B' := 14019 / 50,
        cert := { m := 560, r := 19 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (199 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (291 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (169 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (381 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (479 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (177 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (259 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (62 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (229 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1537200000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 83 / 2000, 57 / 1000, 299 / 4000, 377 / 4000, 93 / 800, 567 / 4000, 43 / 250],
        ds := [783 / 1000000, 287 / 125000, 119 / 31250, 3053 / 500000, 9353 / 1000000, 659 / 50000, 9261 / 500000, 26313 / 1000000, 37959 / 1000000],
        B' := 55289 / 200,
        cert := { m := 552, r := 89 / 100, t := 6 }
      },
      closures := [
        ((1, 10), .pdd (61 / 50) { m := 560, r := 0, t := 1 } 281 0 0 1),
        ((1, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i2_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w13_8 chain_13_P_i2_r3 = true := by
  decide +kernel

def chain_13_P_i2_r4 : WIntervalChainRat := {
  r := 4,
  X := 71182800 / 20417,
  Dcell := 1053,
  W_lo := 23 / 16,
  W_hi := 13 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 16773 / 50,
    cert := { m := 670, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 89 / 2000, 127 / 2000, 147 / 2000, 181 / 2000, 209 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000],
        B' := 7894 / 25,
        cert := { m := 631, r := 13 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (119 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (57 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (257 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (1153 / 1000) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (39 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (6 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (21 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (103 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (427 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (32 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (94 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 255470000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 79 / 2000, 57 / 1000, 299 / 4000, 377 / 4000, 93 / 800, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 44671 / 10000000, 29781 / 5000000, 9927 / 1250000, 105889 / 10000000, 70593 / 5000000, 23531 / 1250000],
        B' := 58929 / 200,
        cert := { m := 589, r := 29 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (69 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (9 / 8) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (3 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (43 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (59 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (83 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (273 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (98 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (269 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (27 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (141 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (93 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (667 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (213 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (443 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (729 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (177 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 9919300000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 83 / 2000, 57 / 1000, 299 / 4000, 377 / 4000, 93 / 800, 567 / 4000],
        ds := [91 / 125000, 2351 / 1000000, 119 / 31250, 3053 / 500000, 9353 / 1000000, 659 / 50000, 9261 / 500000, 26313 / 1000000],
        B' := 1372 / 5,
        cert := { m := 548, r := 4 / 5, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (99 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (23 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (307 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (369 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (221 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (54 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (97 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (279 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i2_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w13_8 chain_13_P_i2_r4 = true := by
  decide +kernel

def chain_13_P_i2_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 23 / 16,
  W_hi := 13 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 65419 / 200,
    cert := { m := 654, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 17 / 1000, 9 / 250, 101 / 2000, 67 / 1000, 181 / 2000, 181 / 2000],
        ds := [1207 / 10000000, 10351 / 10000000, 16387 / 5000000, 43699 / 10000000, 29133 / 5000000, 77689 / 10000000, 51793 / 5000000],
        B' := 11991 / 40,
        cert := { m := 599, r := 11 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (3 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (57 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (163 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (17 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (5 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (333 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 16221000000000000000000,
      nextRow := {
        Rs := [1 / 100, 111 / 4000, 83 / 2000, 57 / 1000, 299 / 4000, 377 / 4000, 93 / 800],
        ds := [3999 / 10000000, 26799 / 10000000, 38083 / 10000000, 61063 / 10000000, 93533 / 10000000, 65903 / 5000000, 185221 / 10000000],
        B' := 54473 / 200,
        cert := { m := 544, r := 73 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (173 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (247 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (79 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (77 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (181 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (497 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (159 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (229 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (227 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (58 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (481 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (389 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (77 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (151 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (61 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (88 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i2_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w13_8 chain_13_P_i2_r5 = true := by
  decide +kernel

def chain_13_P_i2_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 23 / 16,
  W_hi := 13 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 13 / 500, 83 / 2000, 57 / 1000, 299 / 4000, 377 / 4000],
        ds := [1207 / 10000000, 25829 / 10000000, 8369 / 2000000, 61063 / 10000000, 93533 / 10000000, 65903 / 5000000],
        B' := 54321 / 200,
        cert := { m := 543, r := 21 / 100, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (34 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (131 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (181 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (117 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (43 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (263 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (91 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (471 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (7 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (157 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (24 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (166 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (149 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (533 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (163 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i2_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w13_8 chain_13_P_i2_r6 = true := by
  decide +kernel

def chain_13_P_i2_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 23 / 16,
  W_hi := 13 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [13 / 1000, 111 / 4000, 83 / 2000, 57 / 1000, 299 / 4000],
        ds := [27 / 40000, 601 / 250000, 119 / 31250, 3053 / 500000, 9353 / 1000000],
        B' := 50687 / 200,
        cert := { m := 506, r := 87 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (97 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (227 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (72 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (361 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (217 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (433 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (29 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (727 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (133 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (79 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (53 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (133 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i2_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w13_8 chain_13_P_i2_r7 = true := by
  decide +kernel

def chain_13_P_i2_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 23 / 16,
  W_hi := 13 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 80, 111 / 4000, 83 / 2000, 57 / 1000],
        ds := [39 / 62500, 491 / 200000, 119 / 31250, 3053 / 500000],
        B' := 6582 / 25,
        cert := { m := 526, r := 14 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (48 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (283 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (71 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (107 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (569 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (143 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i2_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w13_8 chain_13_P_i2_r8 = true := by
  decide +kernel

def caps_13_w29_16_pairs : List (ℕ × ℕ) :=
  [(7, 500), (111, 4000), (33, 800), (227, 4000), (37, 500), (187, 2000), (461, 4000), (281, 2000), (341, 2000), (831, 4000), (1031, 4000), (0, 1)]
def caps_13_w29_16 : List ℚ := ratCapsToList caps_13_w29_16_pairs
theorem caps_13_w29_16_ok : checkRatCapsNatDyadic 13 2048 29 16 caps_13_w29_16_pairs = true := by
  decide +kernel

def chain_13_P_i3_r3 : WIntervalChainRat := {
  r := 3,
  X := 5408000 / 32453,
  Dcell := 80,
  W_lo := 13 / 8,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 8463 / 25,
    cert := { m := 677, r := 1 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 13466000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 250, 7 / 250, 81 / 2000, 29 / 500, 67 / 1000, 181 / 2000, 193 / 2000, 9 / 70],
        ds := [1207 / 10000000, 4551 / 10000000, 25597 / 10000000, 17123 / 5000000, 23671 / 5000000, 63123 / 10000000, 21041 / 2500000, 112219 / 10000000, 57741 / 2000000],
        B' := 1305 / 4,
        cert := { m := 652, r := 1 / 2, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (537 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (43 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (119 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (29 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (303 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (129 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (447 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (183 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2038900000000000000000000,
      nextRow := {
        Rs := [1 / 182, 29 / 2000, 17 / 500, 101 / 2000, 67 / 1000, 181 / 2000, 1 / 10, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7201 / 10000000, 8379 / 2500000, 44689 / 10000000, 29793 / 5000000, 79449 / 10000000, 26483 / 2500000, 141243 / 10000000, 7533 / 400000],
        B' := 63317 / 200,
        cert := { m := 633, r := 17 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (28 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (29 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (191 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (54 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (46 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (287 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (403 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (439 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (293 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 460690000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 77 / 2000, 227 / 4000, 37 / 500, 187 / 2000, 461 / 4000, 63 / 500, 4 / 25],
        ds := [1207 / 10000000, 1479 / 1000000, 8657 / 2000000, 29853 / 5000000, 9951 / 1250000, 21229 / 2000000, 141527 / 10000000, 188703 / 10000000, 388921 / 10000000],
        B' := 59223 / 200,
        cert := { m := 592, r := 23 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (151 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (149 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (47 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 6), .pdd (147 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (53 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (14 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (87 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (41 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (68 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (129 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (133 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (279 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (231 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (133 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (21 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (22 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (182 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (143 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (24 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 19758000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 111 / 4000, 33 / 800, 227 / 4000, 37 / 500, 187 / 2000, 461 / 4000, 281 / 2000, 341 / 2000],
        ds := [3609 / 10000000, 27189 / 10000000, 4657 / 1250000, 60753 / 10000000, 2819 / 312500, 32659 / 2500000, 90797 / 5000000, 258281 / 10000000, 186581 / 5000000],
        B' := 56069 / 200,
        cert := { m := 560, r := 69 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (199 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (293 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (17 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (383 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (491 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (181 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (133 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (64 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (118 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1746500000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 227 / 4000, 37 / 500, 187 / 2000, 461 / 4000, 281 / 2000, 341 / 2000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 243 / 40000, 451 / 50000, 13063 / 1000000, 18159 / 1000000, 6457 / 250000, 9329 / 250000],
        B' := 27641 / 100,
        cert := { m := 552, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 10), .pdd (59 / 50) { m := 560, r := 0, t := 1 } 281 0 0 1),
        ((1, 11), .pdd (33 / 25) { m := 560, r := 0, t := 1 } 281 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i3_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w29_16 chain_13_P_i3_r3 = true := by
  decide +kernel

def chain_13_P_i3_r4 : WIntervalChainRat := {
  r := 4,
  X := 71182800 / 20417,
  Dcell := 1053,
  W_lo := 13 / 8,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 16773 / 50,
    cert := { m := 670, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 89 / 2000, 127 / 2000, 147 / 2000, 181 / 2000, 209 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000],
        B' := 7894 / 25,
        cert := { m := 631, r := 13 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (119 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (57 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (257 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (1153 / 1000) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (39 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (6 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (21 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (103 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (427 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (32 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (94 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 255470000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 79 / 2000, 227 / 4000, 37 / 500, 187 / 2000, 461 / 4000, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 44671 / 10000000, 29781 / 5000000, 9927 / 1250000, 105889 / 10000000, 70593 / 5000000, 23531 / 1250000],
        B' := 58929 / 200,
        cert := { m := 589, r := 29 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (69 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (9 / 8) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (151 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (54 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (74 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (393 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (169 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (139 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (399 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (137 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (69 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (287 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (118 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (339 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (217 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (453 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (149 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (177 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 9919300000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 227 / 4000, 37 / 500, 187 / 2000, 461 / 4000, 281 / 2000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 243 / 40000, 451 / 50000, 13063 / 1000000, 18159 / 1000000, 6457 / 250000],
        B' := 6878 / 25,
        cert := { m := 550, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (99 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (23 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (371 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (89 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (111 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (99 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (143 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i3_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w29_16 chain_13_P_i3_r4 = true := by
  decide +kernel

def chain_13_P_i3_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 13 / 8,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 65419 / 200,
    cert := { m := 654, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 17 / 1000, 9 / 250, 101 / 2000, 67 / 1000, 181 / 2000, 181 / 2000],
        ds := [1207 / 10000000, 10351 / 10000000, 16387 / 5000000, 43699 / 10000000, 29133 / 5000000, 77689 / 10000000, 51793 / 5000000],
        B' := 11991 / 40,
        cert := { m := 599, r := 11 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (3 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (57 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (163 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (17 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (5 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (333 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 16221000000000000000000,
      nextRow := {
        Rs := [1 / 100, 111 / 4000, 33 / 800, 227 / 4000, 37 / 500, 187 / 2000, 461 / 4000],
        ds := [3999 / 10000000, 26799 / 10000000, 4657 / 1250000, 60753 / 10000000, 2819 / 312500, 32659 / 2500000, 90797 / 5000000],
        B' := 54593 / 200,
        cert := { m := 545, r := 93 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (173 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (249 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (91 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (639 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (233 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (168 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (231 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (59 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (489 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (791 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (57 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (157 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (771 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (25 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (18) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i3_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w29_16 chain_13_P_i3_r5 = true := by
  decide +kernel

def chain_13_P_i3_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 13 / 8,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 13 / 500, 33 / 800, 227 / 4000, 37 / 500, 187 / 2000],
        ds := [1207 / 10000000, 25829 / 10000000, 20509 / 5000000, 60753 / 10000000, 2819 / 312500, 32659 / 2500000],
        B' := 54413 / 200,
        cert := { m := 544, r := 13 / 100, t := 2 }
      },
      closures := [
        ((2, 9), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (34 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (131 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (91 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (173 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (66 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (183 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (237 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (179 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (319 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (122 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (169 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (129 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (303 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (271 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (829 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i3_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w29_16 chain_13_P_i3_r6 = true := by
  decide +kernel

def chain_13_P_i3_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 13 / 8,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [13 / 1000, 111 / 4000, 33 / 800, 227 / 4000, 37 / 500],
        ds := [27 / 40000, 601 / 250000, 149 / 40000, 243 / 40000, 451 / 50000],
        B' := 5077 / 20,
        cert := { m := 507, r := 7 / 10, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (97 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (227 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (29 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (91 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (109 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (583 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (731 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (541 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (201 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (54 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (27 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i3_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w29_16 chain_13_P_i3_r7 = true := by
  decide +kernel

def chain_13_P_i3_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 13 / 8,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 80, 111 / 4000, 33 / 800, 227 / 4000],
        ds := [39 / 62500, 491 / 200000, 149 / 40000, 243 / 40000],
        B' := 13173 / 50,
        cert := { m := 526, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (48 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (57 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (179 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (43 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (213 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (573 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (36 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i3_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w29_16 chain_13_P_i3_r8 = true := by
  decide +kernel

def chain_13_P_i4_r3 : WIntervalChainRat := {
  r := 3,
  X := 83200 / 581,
  Dcell := 80,
  W_lo := 29 / 16,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 67507 / 200,
    cert := { m := 675, r := 7 / 100, t := 2 }
  },
  steps := [
    {
      lamPrev := 13466000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 250, 7 / 250, 81 / 2000, 29 / 500, 67 / 1000, 181 / 2000, 193 / 2000, 9 / 70],
        ds := [1207 / 10000000, 4551 / 10000000, 25597 / 10000000, 17123 / 5000000, 23671 / 5000000, 63123 / 10000000, 21041 / 2500000, 112219 / 10000000, 57741 / 2000000],
        B' := 65053 / 200,
        cert := { m := 650, r := 53 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (537 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (43 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (119 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (29 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (303 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (129 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (447 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (183 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2038900000000000000000000,
      nextRow := {
        Rs := [1 / 182, 29 / 2000, 17 / 500, 101 / 2000, 67 / 1000, 181 / 2000, 1 / 10, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7201 / 10000000, 8379 / 2500000, 44689 / 10000000, 29793 / 5000000, 79449 / 10000000, 26483 / 2500000, 141243 / 10000000, 7533 / 400000],
        B' := 63119 / 200,
        cert := { m := 631, r := 19 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (28 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (29 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (191 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (54 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (46 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (287 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (403 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (439 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (293 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 460690000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 77 / 2000, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 63 / 500, 4 / 25],
        ds := [1207 / 10000000, 1479 / 1000000, 8657 / 2000000, 29853 / 5000000, 9951 / 1250000, 21229 / 2000000, 141527 / 10000000, 188703 / 10000000, 388921 / 10000000],
        B' := 2361 / 8,
        cert := { m := 590, r := 1 / 4, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (151 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (149 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (47 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 6), .pdd (149 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (43 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (283 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (88 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (83 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (11 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (99 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (523 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (27 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (71 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (469 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (169 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (107 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (9 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (186 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (143 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (24 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 19758000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 557 / 4000, 169 / 1000],
        ds := [3609 / 10000000, 27189 / 10000000, 4657 / 1250000, 29247 / 5000000, 44759 / 5000000, 127999 / 10000000, 89001 / 5000000, 126737 / 5000000, 18339 / 500000],
        B' := 5603 / 20,
        cert := { m := 560, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (199 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (293 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (17 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (383 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (101 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (93 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (136 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (131 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (121 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1973000000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 557 / 4000, 169 / 1000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 5849 / 1000000, 8951 / 1000000, 12799 / 1000000, 89 / 5000, 25347 / 1000000, 18339 / 500000],
        B' := 13811 / 50,
        cert := { m := 552, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (113 / 100) { m := 560, r := 0, t := 1 } 281 0 0 1),
        ((1, 11), .pdd (127 / 100) { m := 560, r := 0, t := 1 } 281 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i4_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w2_1 chain_13_P_i4_r3 = true := by
  decide +kernel

def chain_13_P_i4_r4 : WIntervalChainRat := {
  r := 4,
  X := 4448925 / 1351,
  Dcell := 1053,
  W_lo := 29 / 16,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 33509 / 100,
    cert := { m := 670, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 89 / 2000, 127 / 2000, 147 / 2000, 181 / 2000, 209 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000],
        B' := 31539 / 100,
        cert := { m := 630, r := 39 / 50, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (119 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (57 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (257 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (1153 / 1000) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (39 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (6 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (21 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (103 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (427 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (32 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (94 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 255470000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 79 / 2000, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 44671 / 10000000, 29781 / 5000000, 9927 / 1250000, 105889 / 10000000, 70593 / 5000000, 23531 / 1250000],
        B' := 11771 / 40,
        cert := { m := 588, r := 11 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (69 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (9 / 8) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (153 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (219 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (3) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (199 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (141 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (101 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (277 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (7 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (73 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (481 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (69 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (111 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (231 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (761 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (177 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 9919300000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 557 / 4000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 5849 / 1000000, 8951 / 1000000, 12799 / 1000000, 89 / 5000, 25347 / 1000000],
        B' := 27543 / 100,
        cert := { m := 550, r := 43 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (99 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (23 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (371 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (89 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (57 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (203 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (293 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i4_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w2_1 chain_13_P_i4_r4 = true := by
  decide +kernel

def chain_13_P_i4_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 29 / 16,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 65419 / 200,
    cert := { m := 654, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 17 / 1000, 9 / 250, 101 / 2000, 67 / 1000, 181 / 2000, 181 / 2000],
        ds := [1207 / 10000000, 10351 / 10000000, 16387 / 5000000, 43699 / 10000000, 29133 / 5000000, 77689 / 10000000, 51793 / 5000000],
        B' := 11991 / 40,
        cert := { m := 599, r := 11 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (3 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (57 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (163 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (17 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (5 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (333 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 16221000000000000000000,
      nextRow := {
        Rs := [1 / 100, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000],
        ds := [3999 / 10000000, 26799 / 10000000, 4657 / 1250000, 29247 / 5000000, 44759 / 5000000, 127999 / 10000000, 89001 / 5000000],
        B' := 6838 / 25,
        cert := { m := 547, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (173 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (249 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (369 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (253 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (647 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (118 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (34 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (187 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (12) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (497 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (161 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (58 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (16) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (197 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (127 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (92 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i4_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w2_1 chain_13_P_i4_r5 = true := by
  decide +kernel

def chain_13_P_i4_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 29 / 16,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 13 / 500, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000],
        ds := [1207 / 10000000, 25829 / 10000000, 20509 / 5000000, 29247 / 5000000, 44759 / 5000000, 127999 / 10000000],
        B' := 27249 / 100,
        cert := { m := 544, r := 49 / 50, t := 6 }
      },
      closures := [
        ((2, 9), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (34 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (131 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (91 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (7 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (67 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (37 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (24 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (181 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (323 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (247 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (171 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (131 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (77 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (551 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (843 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i4_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w2_1 chain_13_P_i4_r6 = true := by
  decide +kernel

def chain_13_P_i4_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 29 / 16,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [13 / 1000, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000],
        ds := [27 / 40000, 601 / 250000, 149 / 40000, 5849 / 1000000, 8951 / 1000000],
        B' := 50829 / 200,
        cert := { m := 508, r := 29 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (97 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (227 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (29 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (91 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (441 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (591 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (741 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (137 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (407 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (109 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i4_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w2_1 chain_13_P_i4_r7 = true := by
  decide +kernel

def chain_13_P_i4_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 29 / 16,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 80, 111 / 4000, 33 / 800, 9 / 160],
        ds := [39 / 62500, 491 / 200000, 149 / 40000, 5849 / 1000000],
        B' := 52741 / 200,
        cert := { m := 527, r := 41 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (48 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (57 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (179 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (43 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (431 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (29 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (729 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i4_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w2_1 chain_13_P_i4_r8 = true := by
  decide +kernel

def caps_13_w35_16_pairs : List (ℕ × ℕ) :=
  [(7, 500), (111, 4000), (33, 800), (223, 4000), (73, 1000), (23, 250), (227, 2000), (553, 4000), (671, 4000), (409, 2000), (127, 500), (0, 1)]
def caps_13_w35_16 : List ℚ := ratCapsToList caps_13_w35_16_pairs
theorem caps_13_w35_16_ok : checkRatCapsNatDyadic 13 2048 35 16 caps_13_w35_16_pairs = true := by
  decide +kernel

def chain_13_P_i5_r3 : WIntervalChainRat := {
  r := 3,
  X := 2704000 / 22193,
  Dcell := 80,
  W_lo := 2,
  W_hi := 35 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 67297 / 200,
    cert := { m := 672, r := 97 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 13466000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 250, 7 / 250, 81 / 2000, 29 / 500, 67 / 1000, 181 / 2000, 193 / 2000, 9 / 70],
        ds := [1207 / 10000000, 4551 / 10000000, 25597 / 10000000, 17123 / 5000000, 23671 / 5000000, 63123 / 10000000, 21041 / 2500000, 112219 / 10000000, 57741 / 2000000],
        B' := 64843 / 200,
        cert := { m := 648, r := 43 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (537 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (43 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (119 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (29 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (303 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (129 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (447 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (183 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2038900000000000000000000,
      nextRow := {
        Rs := [1 / 182, 29 / 2000, 17 / 500, 101 / 2000, 67 / 1000, 181 / 2000, 1 / 10, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7201 / 10000000, 8379 / 2500000, 44689 / 10000000, 29793 / 5000000, 79449 / 10000000, 26483 / 2500000, 141243 / 10000000, 7533 / 400000],
        B' := 62909 / 200,
        cert := { m := 629, r := 9 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (28 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (29 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (191 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (54 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (46 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (287 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (403 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (439 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (293 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 460690000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 77 / 2000, 223 / 4000, 73 / 1000, 23 / 250, 227 / 2000, 63 / 500, 4 / 25],
        ds := [1207 / 10000000, 1479 / 1000000, 8657 / 2000000, 29853 / 5000000, 9951 / 1250000, 21229 / 2000000, 141527 / 10000000, 188703 / 10000000, 388921 / 10000000],
        B' := 11763 / 40,
        cert := { m := 588, r := 3 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (151 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (149 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (47 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 6), .pdd (151 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (217 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (287 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (357 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (42 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (139 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (401 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (529 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (69 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (289 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (239 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (172 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (109 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (457 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (189 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (143 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (24 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 19758000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 111 / 4000, 33 / 800, 223 / 4000, 73 / 1000, 23 / 250, 227 / 2000, 553 / 4000, 671 / 4000],
        ds := [3609 / 10000000, 27189 / 10000000, 4657 / 1250000, 28127 / 5000000, 22207 / 2500000, 125387 / 10000000, 22089 / 1250000, 249207 / 10000000, 361043 / 10000000],
        B' := 1399 / 5,
        cert := { m := 559, r := 3 / 5, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (199 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (293 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (17 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (383 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (103 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (189 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (139 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (67 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (124 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2196800000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 223 / 4000, 73 / 1000, 23 / 250, 227 / 2000, 553 / 4000, 671 / 4000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 9 / 1600, 4441 / 500000, 6269 / 500000, 17671 / 1000000, 623 / 25000, 4513 / 125000],
        B' := 55173 / 200,
        cert := { m := 551, r := 73 / 100, t := 6 }
      },
      closures := [
        ((1, 10), .pdd (53 / 50) { m := 559, r := 0, t := 1 } 280 0 0 1),
        ((1, 11), .pdd (6 / 5) { m := 559, r := 0, t := 1 } 280 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i5_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w35_16 chain_13_P_i5_r3 = true := by
  decide +kernel

def chain_13_P_i5_r4 : WIntervalChainRat := {
  r := 4,
  X := 7909200 / 2681,
  Dcell := 1053,
  W_lo := 2,
  W_hi := 35 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 2675 / 8,
    cert := { m := 668, r := 3 / 4, t := 4 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 89 / 2000, 127 / 2000, 147 / 2000, 181 / 2000, 209 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000],
        B' := 12587 / 40,
        cert := { m := 629, r := 7 / 20, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (119 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (57 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (257 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (1153 / 1000) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (39 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (6 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (21 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (103 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (427 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (32 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (94 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 255470000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 79 / 2000, 223 / 4000, 73 / 1000, 23 / 250, 227 / 2000, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 44671 / 10000000, 29781 / 5000000, 9927 / 1250000, 105889 / 10000000, 70593 / 5000000, 23531 / 1250000],
        B' := 7339 / 25,
        cert := { m := 587, r := 3 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (69 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (9 / 8) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (111 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (76 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (403 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (173 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (57 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (409 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (561 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (71 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (297 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (489 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (701 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (9 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (47 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (387 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (177 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 9919300000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 223 / 4000, 73 / 1000, 23 / 250, 227 / 2000, 553 / 4000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 9 / 1600, 4441 / 500000, 6269 / 500000, 17671 / 1000000, 623 / 25000],
        B' := 27531 / 100,
        cert := { m := 550, r := 31 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (99 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (23 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (371 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (89 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (58 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (104 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (299 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i5_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w35_16 chain_13_P_i5_r4 = true := by
  decide +kernel

def chain_13_P_i5_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 2,
  W_hi := 35 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 65419 / 200,
    cert := { m := 654, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 17 / 1000, 9 / 250, 101 / 2000, 67 / 1000, 181 / 2000, 181 / 2000],
        ds := [1207 / 10000000, 10351 / 10000000, 16387 / 5000000, 43699 / 10000000, 29133 / 5000000, 77689 / 10000000, 51793 / 5000000],
        B' := 11991 / 40,
        cert := { m := 599, r := 11 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (3 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (57 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (163 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (17 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (5 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (333 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 16221000000000000000000,
      nextRow := {
        Rs := [1 / 100, 111 / 4000, 33 / 800, 223 / 4000, 73 / 1000, 23 / 250, 227 / 2000],
        ds := [3999 / 10000000, 26799 / 10000000, 4657 / 1250000, 28127 / 5000000, 22207 / 2500000, 125387 / 10000000, 22089 / 1250000],
        B' := 54801 / 200,
        cert := { m := 548, r := 1 / 100, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (173 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (249 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (373 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (513 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (164 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (477 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (689 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (473 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (253 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (819 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (59 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (81 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (801 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (13) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (187 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i5_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w35_16 chain_13_P_i5_r5 = true := by
  decide +kernel

def chain_13_P_i5_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 2,
  W_hi := 35 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 13 / 500, 33 / 800, 223 / 4000, 73 / 1000, 23 / 250],
        ds := [1207 / 10000000, 25829 / 10000000, 20509 / 5000000, 28127 / 5000000, 22207 / 2500000, 125387 / 10000000],
        B' := 27293 / 100,
        cert := { m := 545, r := 43 / 50, t := 6 }
      },
      closures := [
        ((2, 9), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (34 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (131 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (91 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (177 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (271 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (15 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (243 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (183 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (327 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (173 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (67 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (157 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (561 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (857 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i5_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w35_16 chain_13_P_i5_r6 = true := by
  decide +kernel

def chain_13_P_i5_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 2,
  W_hi := 35 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [13 / 1000, 111 / 4000, 33 / 800, 223 / 4000, 73 / 1000],
        ds := [27 / 40000, 601 / 250000, 149 / 40000, 9 / 1600, 4441 / 500000],
        B' := 5089 / 20,
        cert := { m := 508, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (97 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (227 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (29 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (91 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (223 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (299 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (15 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (277 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (206 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (11) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i5_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w35_16 chain_13_P_i5_r7 = true := by
  decide +kernel

def chain_13_P_i5_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 2,
  W_hi := 35 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 80, 111 / 4000, 33 / 800, 223 / 4000],
        ds := [39 / 62500, 491 / 200000, 149 / 40000, 9 / 1600],
        B' := 6599 / 25,
        cert := { m := 527, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (48 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (57 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (179 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (43 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (587 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (369 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i5_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w35_16 chain_13_P_i5_r8 = true := by
  decide +kernel

def caps_13_w19_8_pairs : List (ℕ × ℕ) :=
  [(7, 500), (111, 4000), (33, 800), (111, 2000), (29, 400), (73, 800), (9, 80), (549, 4000), (333, 2000), (813, 4000), (101, 400), (0, 1)]
def caps_13_w19_8 : List ℚ := ratCapsToList caps_13_w19_8_pairs
theorem caps_13_w19_8_ok : checkRatCapsNatDyadic 13 2048 19 8 caps_13_w19_8_pairs = true := by
  decide +kernel

def chain_13_P_i6_r3 : WIntervalChainRat := {
  r := 3,
  X := 5408000 / 51707,
  Dcell := 80,
  W_lo := 35 / 16,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 67099 / 200,
    cert := { m := 670, r := 99 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 13466000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 250, 7 / 250, 81 / 2000, 29 / 500, 67 / 1000, 181 / 2000, 193 / 2000, 9 / 70],
        ds := [1207 / 10000000, 4551 / 10000000, 25597 / 10000000, 17123 / 5000000, 23671 / 5000000, 63123 / 10000000, 21041 / 2500000, 112219 / 10000000, 57741 / 2000000],
        B' := 12929 / 40,
        cert := { m := 646, r := 9 / 20, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (537 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (43 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (119 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (29 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (303 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (129 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (447 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (183 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2038900000000000000000000,
      nextRow := {
        Rs := [1 / 182, 29 / 2000, 17 / 500, 101 / 2000, 67 / 1000, 181 / 2000, 1 / 10, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7201 / 10000000, 8379 / 2500000, 44689 / 10000000, 29793 / 5000000, 79449 / 10000000, 26483 / 2500000, 141243 / 10000000, 7533 / 400000],
        B' := 62711 / 200,
        cert := { m := 627, r := 11 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (28 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (29 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (191 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (54 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (46 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (287 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (403 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (439 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (293 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 460690000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 77 / 2000, 111 / 2000, 29 / 400, 73 / 800, 9 / 80, 63 / 500, 4 / 25],
        ds := [1207 / 10000000, 1479 / 1000000, 8657 / 2000000, 29853 / 5000000, 9951 / 1250000, 21229 / 2000000, 141527 / 10000000, 188703 / 10000000, 388921 / 10000000],
        B' := 58617 / 200,
        cert := { m := 586, r := 17 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (151 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (149 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (47 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 6), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (219 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (72 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (359 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (17 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (141 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (203 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (107 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (7 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (147 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (243 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (699 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (111 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (467 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (193 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (143 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (24 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 19758000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 29 / 400, 73 / 800, 9 / 80, 549 / 4000, 333 / 2000],
        ds := [3609 / 10000000, 27189 / 10000000, 4657 / 1250000, 55141 / 10000000, 87031 / 10000000, 307 / 25000, 17317 / 1000000, 247227 / 10000000, 355351 / 10000000],
        B' := 27949 / 100,
        cert := { m := 558, r := 49 / 50, t := 8 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (199 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (293 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (17 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (383 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (21 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (193 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (142 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (69 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (127 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2440900000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 111 / 2000, 29 / 400, 73 / 800, 9 / 80, 549 / 4000, 333 / 2000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 2757 / 500000, 8703 / 1000000, 307 / 25000, 17317 / 1000000, 12361 / 500000, 7107 / 200000],
        B' := 6889 / 25,
        cert := { m := 551, r := 3 / 25, t := 2 }
      },
      closures := [
        ((1, 10), .pdd (1) { m := 558, r := 0, t := 1 } 280 0 0 1),
        ((1, 11), .pdd (57 / 50) { m := 558, r := 0, t := 1 } 280 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i6_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w19_8 chain_13_P_i6_r3 = true := by
  decide +kernel

def chain_13_P_i6_r4 : WIntervalChainRat := {
  r := 4,
  X := 71182800 / 26693,
  Dcell := 1053,
  W_lo := 35 / 16,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 66743 / 200,
    cert := { m := 667, r := 43 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 89 / 2000, 127 / 2000, 147 / 2000, 181 / 2000, 209 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000],
        B' := 15701 / 50,
        cert := { m := 628, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 11), .pdd (119 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (57 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (257 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (1153 / 1000) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (39 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (6 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (21 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (103 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (427 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (32 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (94 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 255470000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 79 / 2000, 111 / 2000, 29 / 400, 73 / 800, 9 / 80, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 44671 / 10000000, 29781 / 5000000, 9927 / 1250000, 105889 / 10000000, 70593 / 5000000, 23531 / 1250000],
        B' := 58581 / 200,
        cert := { m := 585, r := 81 / 100, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (69 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (9 / 8) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (31 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (223 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (153 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (203 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (7 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (72 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (207 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (142 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (29 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (151 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (497 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (357 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (23 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (24 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (79 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (177 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 9919300000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 29 / 400, 73 / 800, 9 / 80, 549 / 4000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 8703 / 1000000, 307 / 25000, 17317 / 1000000, 12361 / 500000],
        B' := 55047 / 200,
        cert := { m := 550, r := 47 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (99 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (23 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (371 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (89 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (59 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (106 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (61 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i6_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w19_8 chain_13_P_i6_r4 = true := by
  decide +kernel

def chain_13_P_i6_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7881,
  Dcell := 13609,
  W_lo := 35 / 16,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 65369 / 200,
    cert := { m := 653, r := 69 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 17 / 1000, 9 / 250, 101 / 2000, 67 / 1000, 181 / 2000, 181 / 2000],
        ds := [1207 / 10000000, 10351 / 10000000, 16387 / 5000000, 43699 / 10000000, 29133 / 5000000, 77689 / 10000000, 51793 / 5000000],
        B' := 11981 / 40,
        cert := { m := 599, r := 1 / 20, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (3 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (57 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (163 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (17 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (5 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (333 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 16221000000000000000000,
      nextRow := {
        Rs := [1 / 100, 111 / 4000, 33 / 800, 111 / 2000, 29 / 400, 73 / 800, 9 / 80],
        ds := [3999 / 10000000, 26799 / 10000000, 4657 / 1250000, 55141 / 10000000, 87031 / 10000000, 307 / 25000, 17317 / 1000000],
        B' := 54857 / 200,
        cert := { m := 548, r := 57 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (173 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (249 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (94 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (129 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (33 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (483 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (697 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (479 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (61 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (103 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (833 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (12) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (33 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (409 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (66 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (191 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i6_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w19_8 chain_13_P_i6_r5 = true := by
  decide +kernel

def chain_13_P_i6_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 35 / 16,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 13 / 500, 33 / 800, 111 / 2000, 29 / 400, 73 / 800],
        ds := [1207 / 10000000, 25829 / 10000000, 20509 / 5000000, 55141 / 10000000, 87031 / 10000000, 307 / 25000],
        B' := 27333 / 100,
        cert := { m := 546, r := 33 / 50, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (34 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (131 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (91 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (89 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (273 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (377 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (489 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (37 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (331 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (253 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (7) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (34 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (319 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (571 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (218 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i6_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w19_8 chain_13_P_i6_r6 = true := by
  decide +kernel

def chain_13_P_i6_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 35 / 16,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [13 / 1000, 111 / 4000, 33 / 800, 111 / 2000, 29 / 400],
        ds := [27 / 40000, 601 / 250000, 149 / 40000, 2757 / 500000, 8703 / 1000000],
        B' := 25471 / 100,
        cert := { m := 509, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (97 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (227 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (29 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (91 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (449 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (301 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (151 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (561 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (417 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i6_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w19_8 chain_13_P_i6_r7 = true := by
  decide +kernel

def chain_13_P_i6_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 35 / 16,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 80, 111 / 4000, 33 / 800, 111 / 2000],
        ds := [39 / 62500, 491 / 200000, 149 / 40000, 2757 / 500000],
        B' := 26409 / 100,
        cert := { m := 528, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (48 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (57 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (179 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (43 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (22 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (591 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (371 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i6_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w19_8 chain_13_P_i6_r8 = true := by
  decide +kernel

def caps_13_w11_4_pairs : List (ℕ × ℕ) :=
  [(7, 500), (111, 4000), (33, 800), (111, 2000), (143, 2000), (361, 4000), (89, 800), (271, 2000), (329, 2000), (803, 4000), (999, 4000), (0, 1)]
def caps_13_w11_4 : List ℚ := ratCapsToList caps_13_w11_4_pairs
theorem caps_13_w11_4_ok : checkRatCapsNatDyadic 13 2048 11 4 caps_13_w11_4_pairs = true := by
  decide +kernel

def chain_13_P_i7_r3 : WIntervalChainRat := {
  r := 3,
  X := 1081600 / 11959,
  Dcell := 80,
  W_lo := 19 / 8,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 6691 / 20,
    cert := { m := 669, r := 1 / 10, t := 2 }
  },
  steps := [
    {
      lamPrev := 13466000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 250, 7 / 250, 81 / 2000, 29 / 500, 67 / 1000, 181 / 2000, 193 / 2000, 9 / 70],
        ds := [1207 / 10000000, 4551 / 10000000, 25597 / 10000000, 17123 / 5000000, 23671 / 5000000, 63123 / 10000000, 21041 / 2500000, 112219 / 10000000, 57741 / 2000000],
        B' := 8057 / 25,
        cert := { m := 644, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (537 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (43 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (119 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (29 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (303 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (129 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (447 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (183 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2038900000000000000000000,
      nextRow := {
        Rs := [1 / 182, 29 / 2000, 17 / 500, 101 / 2000, 67 / 1000, 361 / 4000, 1 / 10, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7201 / 10000000, 8379 / 2500000, 44689 / 10000000, 29793 / 5000000, 79449 / 10000000, 26483 / 2500000, 141243 / 10000000, 7533 / 400000],
        B' := 31261 / 100,
        cert := { m := 625, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (28 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (29 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (191 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (54 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (46 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (287 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (403 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (153 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (283 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (441 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (293 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 460690000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 77 / 2000, 111 / 2000, 143 / 2000, 361 / 4000, 89 / 800, 63 / 500, 4 / 25],
        ds := [1207 / 10000000, 1479 / 1000000, 8657 / 2000000, 29853 / 5000000, 9951 / 1250000, 21229 / 2000000, 141527 / 10000000, 188703 / 10000000, 388921 / 10000000],
        B' := 14607 / 50,
        cert := { m := 584, r := 7 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (151 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (149 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (47 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 6), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (219 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (72 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (359 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (7 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (289 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (104 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (137 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (229 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (24 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (397 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (143 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (24 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 19758000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 143 / 2000, 361 / 4000, 89 / 800, 271 / 2000, 329 / 2000],
        ds := [3609 / 10000000, 27189 / 10000000, 4657 / 1250000, 55141 / 10000000, 81271 / 10000000, 1213 / 100000, 169243 / 10000000, 239323 / 10000000, 69593 / 2000000],
        B' := 27957 / 100,
        cert := { m := 559, r := 7 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (199 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (293 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (17 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (383 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (109 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (147 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (143 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (132 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2856400000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 111 / 2000, 143 / 2000, 361 / 4000, 89 / 800, 271 / 2000, 329 / 2000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 2757 / 500000, 8127 / 1000000, 1213 / 100000, 4231 / 250000, 5983 / 250000, 8699 / 250000],
        B' := 55127 / 200,
        cert := { m := 551, r := 27 / 100, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (39 / 40) { m := 559, r := 0, t := 1 } 280 0 0 1),
        ((1, 11), .pdd (111 / 100) { m := 559, r := 0, t := 1 } 280 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i7_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w11_4 chain_13_P_i7_r3 = true := by
  decide +kernel

def chain_13_P_i7_r4 : WIntervalChainRat := {
  r := 4,
  X := 35591400 / 14971,
  Dcell := 1053,
  W_lo := 19 / 8,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 33297 / 100,
    cert := { m := 665, r := 47 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 89 / 2000, 127 / 2000, 147 / 2000, 181 / 2000, 209 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000],
        B' := 12531 / 40,
        cert := { m := 626, r := 11 / 20, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (119 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (57 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (257 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (1153 / 1000) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (39 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (6 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (21 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (103 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (427 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (32 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (94 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 255470000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 79 / 2000, 111 / 2000, 143 / 2000, 361 / 4000, 89 / 800, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 44671 / 10000000, 29781 / 5000000, 9927 / 1250000, 105889 / 10000000, 70593 / 5000000, 23531 / 1250000],
        B' := 58431 / 200,
        cert := { m := 584, r := 31 / 100, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (69 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (9 / 8) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (31 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (223 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (153 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (203 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (9 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (74 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (291 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (509 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (73 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (237 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (247 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (203 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (177 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 9919300000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 143 / 2000, 361 / 4000, 89 / 800, 271 / 2000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 8127 / 1000000, 1213 / 100000, 4231 / 250000, 5983 / 250000],
        B' := 2203 / 8,
        cert := { m := 550, r := 3 / 4, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (99 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (23 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (371 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (89 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (123 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (22) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (158 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i7_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w11_4 chain_13_P_i7_r4 = true := by
  decide +kernel

def chain_13_P_i7_r5 : WIntervalChainRat := {
  r := 5,
  X := 14838200 / 279,
  Dcell := 13609,
  W_lo := 19 / 8,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 8156 / 25,
    cert := { m := 652, r := 12 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 17 / 1000, 9 / 250, 101 / 2000, 67 / 1000, 361 / 4000, 181 / 2000],
        ds := [1207 / 10000000, 10351 / 10000000, 16387 / 5000000, 43699 / 10000000, 29133 / 5000000, 77689 / 10000000, 51793 / 5000000],
        B' := 7473 / 25,
        cert := { m := 597, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (3 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (57 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (163 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (17 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (63 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (5 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (431 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (333 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 16221000000000000000000,
      nextRow := {
        Rs := [1 / 100, 111 / 4000, 33 / 800, 111 / 2000, 143 / 2000, 361 / 4000, 89 / 800],
        ds := [3999 / 10000000, 26799 / 10000000, 4657 / 1250000, 55141 / 10000000, 81271 / 10000000, 1213 / 100000, 169243 / 10000000],
        B' := 54871 / 200,
        cert := { m := 548, r := 71 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (173 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (249 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (94 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (129 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (33 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (99 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (357 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (981 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (25 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (841 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (68 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (98 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i7_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w11_4 chain_13_P_i7_r5 = true := by
  decide +kernel

def chain_13_P_i7_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 19 / 8,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 13 / 500, 33 / 800, 111 / 2000, 143 / 2000, 361 / 4000],
        ds := [1207 / 10000000, 25829 / 10000000, 20509 / 5000000, 55141 / 10000000, 81271 / 10000000, 1213 / 100000],
        B' := 54771 / 200,
        cert := { m := 547, r := 71 / 100, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (34 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (131 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (91 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (89 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (273 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (377 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (489 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (19 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (339 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (259 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (359 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (327 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (146 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (893 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i7_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w11_4 chain_13_P_i7_r6 = true := by
  decide +kernel

def chain_13_P_i7_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 19 / 8,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [13 / 1000, 111 / 4000, 33 / 800, 111 / 2000, 143 / 2000],
        ds := [27 / 40000, 601 / 250000, 149 / 40000, 2757 / 500000, 8127 / 1000000],
        B' := 51031 / 200,
        cert := { m := 510, r := 31 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (97 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (227 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (29 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (91 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (449 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (301 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (151 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (23 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (427 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (57 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i7_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w11_4 chain_13_P_i7_r7 = true := by
  decide +kernel

def chain_13_P_i7_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 19 / 8,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 80, 111 / 4000, 33 / 800, 111 / 2000],
        ds := [39 / 62500, 491 / 200000, 149 / 40000, 2757 / 500000],
        B' := 26409 / 100,
        cert := { m := 528, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (48 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (57 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (179 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (43 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (22 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (591 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (371 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i7_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w11_4 chain_13_P_i7_r8 = true := by
  decide +kernel

def caps_13_w7_2_pairs : List (ℕ × ℕ) :=
  [(7, 500), (111, 4000), (33, 800), (111, 2000), (283, 4000), (353, 4000), (109, 1000), (531, 4000), (323, 2000), (789, 4000), (983, 4000), (0, 1)]
def caps_13_w7_2 : List ℚ := ratCapsToList caps_13_w7_2_pairs
theorem caps_13_w7_2_ok : checkRatCapsNatDyadic 13 2048 7 2 caps_13_w7_2_pairs = true := by
  decide +kernel

def chain_13_P_i8_r3 : WIntervalChainRat := {
  r := 3,
  X := 108160 / 1571,
  Dcell := 80,
  W_lo := 11 / 4,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 13311 / 40,
    cert := { m := 665, r := 11 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 13466000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 250, 7 / 250, 81 / 2000, 29 / 500, 67 / 1000, 181 / 2000, 193 / 2000, 9 / 70],
        ds := [1207 / 10000000, 4551 / 10000000, 25597 / 10000000, 17123 / 5000000, 23671 / 5000000, 63123 / 10000000, 21041 / 2500000, 112219 / 10000000, 57741 / 2000000],
        B' := 64101 / 200,
        cert := { m := 641, r := 1 / 100, t := 2 }
      },
      closures := [
        ((2, 11), .pdd (537 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (43 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (119 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (29 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (303 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (129 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (447 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (183 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2038900000000000000000000,
      nextRow := {
        Rs := [1 / 182, 29 / 2000, 17 / 500, 101 / 2000, 67 / 1000, 353 / 4000, 1 / 10, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7201 / 10000000, 8379 / 2500000, 44689 / 10000000, 29793 / 5000000, 79449 / 10000000, 26483 / 2500000, 141243 / 10000000, 7533 / 400000],
        B' := 62167 / 200,
        cert := { m := 621, r := 67 / 100, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (28 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (29 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (191 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (54 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (46 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (287 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (403 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (8 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (74 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (463 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (293 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 460690000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 77 / 2000, 111 / 2000, 283 / 4000, 353 / 4000, 109 / 1000, 63 / 500, 4 / 25],
        ds := [1207 / 10000000, 1479 / 1000000, 8657 / 2000000, 29853 / 5000000, 9951 / 1250000, 21229 / 2000000, 141527 / 10000000, 188703 / 10000000, 388921 / 10000000],
        B' := 58073 / 200,
        cert := { m := 580, r := 73 / 100, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (151 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (149 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (47 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 6), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (219 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (72 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (359 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (89 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (147 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (423 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (559 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (12 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (101 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (417 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (143 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (24 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 19758000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 353 / 4000, 109 / 1000, 531 / 4000, 323 / 2000],
        ds := [3609 / 10000000, 27189 / 10000000, 4657 / 1250000, 55141 / 10000000, 19251 / 2500000, 13911 / 1250000, 163701 / 10000000, 229639 / 10000000, 338353 / 10000000],
        B' := 2235 / 8,
        cert := { m := 558, r := 3 / 4, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (199 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (293 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (17 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (383 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (23 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (106 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (156 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (151 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (279 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 3641000000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 353 / 4000, 109 / 1000, 531 / 4000, 323 / 2000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 2757 / 500000, 77 / 10000, 1391 / 125000, 1637 / 100000, 22963 / 1000000, 6767 / 200000],
        B' := 6886 / 25,
        cert := { m := 550, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 10), .pdd (113 / 125) { m := 558, r := 0, t := 1 } 280 0 0 1),
        ((1, 11), .pdd (26 / 25) { m := 558, r := 0, t := 1 } 280 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i8_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w7_2 chain_13_P_i8_r3 = true := by
  decide +kernel

def chain_13_P_i8_r4 : WIntervalChainRat := {
  r := 4,
  X := 35591400 / 19667,
  Dcell := 1053,
  W_lo := 11 / 4,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 66239 / 200,
    cert := { m := 662, r := 39 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 89 / 2000, 127 / 2000, 147 / 2000, 181 / 2000, 209 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000],
        B' := 623 / 2,
        cert := { m := 623, r := 0, t := 1 }
      },
      closures := [
        ((2, 11), .pdd (119 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (57 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (257 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (1153 / 1000) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (39 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (6 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (21 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (103 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (427 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (32 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (94 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 255470000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 79 / 2000, 111 / 2000, 283 / 4000, 353 / 4000, 109 / 1000, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 44671 / 10000000, 29781 / 5000000, 9927 / 1250000, 105889 / 10000000, 70593 / 5000000, 23531 / 1250000],
        B' := 58077 / 200,
        cert := { m := 580, r := 77 / 100, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (69 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (9 / 8) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (31 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (223 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (153 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (203 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (183 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (301 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (108 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (148 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (81 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (533 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (153 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (249 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (519 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (427 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (177 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 9919300000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 353 / 4000, 109 / 1000, 531 / 4000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1391 / 125000, 1637 / 100000, 22963 / 1000000],
        B' := 275,
        cert := { m := 550, r := 0, t := 1 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (99 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (23 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (371 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (89 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (13) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (233 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (67 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i8_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w7_2 chain_13_P_i8_r4 = true := by
  decide +kernel

def chain_13_P_i8_r5 : WIntervalChainRat := {
  r := 5,
  X := 57498025 / 1231,
  Dcell := 13609,
  W_lo := 11 / 4,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 65079 / 200,
    cert := { m := 650, r := 79 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 17 / 1000, 9 / 250, 101 / 2000, 67 / 1000, 353 / 4000, 181 / 2000],
        ds := [1207 / 10000000, 10351 / 10000000, 16387 / 5000000, 43699 / 10000000, 29133 / 5000000, 77689 / 10000000, 51793 / 5000000],
        B' := 11923 / 40,
        cert := { m := 596, r := 3 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (3 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (57 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (163 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (17 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (33 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (131 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (113 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (333 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 16221000000000000000000,
      nextRow := {
        Rs := [1 / 100, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 353 / 4000, 109 / 1000],
        ds := [3999 / 10000000, 26799 / 10000000, 4657 / 1250000, 55141 / 10000000, 19251 / 2500000, 13911 / 1250000, 163701 / 10000000],
        B' := 6866 / 25,
        cert := { m := 549, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (173 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (249 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (94 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (129 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (33 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (126 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (727 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (999 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (64 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (221 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (143 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (103 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i8_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w7_2 chain_13_P_i8_r5 = true := by
  decide +kernel

def chain_13_P_i8_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 11 / 4,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 13 / 500, 33 / 800, 111 / 2000, 283 / 4000, 353 / 4000],
        ds := [1207 / 10000000, 25829 / 10000000, 20509 / 5000000, 55141 / 10000000, 19251 / 2500000, 13911 / 1250000],
        B' := 54953 / 200,
        cert := { m := 549, r := 53 / 100, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (34 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (131 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (91 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (89 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (273 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (377 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (489 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (193 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (69 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (132 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (731 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (171 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (153 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (234 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i8_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w7_2 chain_13_P_i8_r6 = true := by
  decide +kernel

def chain_13_P_i8_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 11 / 4,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [13 / 1000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000],
        ds := [27 / 40000, 601 / 250000, 149 / 40000, 2757 / 500000, 77 / 10000],
        B' := 51101 / 200,
        cert := { m := 511, r := 1 / 100, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (97 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (227 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (29 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (91 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (449 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (301 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (151 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (117 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (87 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (117 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i8_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w7_2 chain_13_P_i8_r7 = true := by
  decide +kernel

def chain_13_P_i8_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 11 / 4,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 80, 111 / 4000, 33 / 800, 111 / 2000],
        ds := [39 / 62500, 491 / 200000, 149 / 40000, 2757 / 500000],
        B' := 26409 / 100,
        cert := { m := 528, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (48 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (57 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (179 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (43 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (22 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (591 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (371 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i8_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w7_2 chain_13_P_i8_r8 = true := by
  decide +kernel

def chain_13_P_i9_r3 : WIntervalChainRat := {
  r := 3,
  X := 1081600 / 25733,
  Dcell := 80,
  W_lo := 7 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 32957 / 100,
    cert := { m := 659, r := 7 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 13466000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 250, 7 / 250, 81 / 2000, 29 / 500, 67 / 1000, 181 / 2000, 193 / 2000, 9 / 70],
        ds := [1207 / 10000000, 4551 / 10000000, 25597 / 10000000, 17123 / 5000000, 23671 / 5000000, 63123 / 10000000, 21041 / 2500000, 112219 / 10000000, 57741 / 2000000],
        B' := 3173 / 10,
        cert := { m := 634, r := 3 / 5, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (537 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (43 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (119 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (29 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (303 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (129 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (447 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (171 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (183 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2038900000000000000000000,
      nextRow := {
        Rs := [1 / 182, 29 / 2000, 17 / 500, 101 / 2000, 67 / 1000, 351 / 4000, 1 / 10, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7201 / 10000000, 8379 / 2500000, 44689 / 10000000, 29793 / 5000000, 79449 / 10000000, 26483 / 2500000, 141243 / 10000000, 7533 / 400000],
        B' := 30763 / 100,
        cert := { m := 615, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (28 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (29 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (191 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (54 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (46 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (287 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (403 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (81 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (3) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (117 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (127 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (293 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 460690000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 77 / 2000, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 627 / 4000],
        ds := [1207 / 10000000, 1479 / 1000000, 8657 / 2000000, 29853 / 5000000, 9951 / 1250000, 21229 / 2000000, 141527 / 10000000, 188703 / 10000000, 347747 / 10000000],
        B' := 57577 / 200,
        cert := { m := 575, r := 77 / 100, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (151 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 7), .pdd (113 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (149 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (47 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 6), .pdd (38 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (219 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (72 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (359 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (89 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (147 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (423 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (559 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (251 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (132 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (873 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (153 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (128 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 22097000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000],
        ds := [3239 / 10000000, 27559 / 10000000, 4657 / 1250000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000, 53207 / 2500000, 311981 / 10000000],
        B' := 55717 / 200,
        cert := { m := 557, r := 17 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (537 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (83 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (97 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (283 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (33 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (373 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (113 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (213 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (317 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 5280300000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000, 15599 / 500000],
        B' := 54807 / 200,
        cert := { m := 548, r := 7 / 100, t := 2 }
      },
      closures := [
        ((1, 10), .pdd (763 / 1000) { m := 557, r := 0, t := 1 } 279 1 4 10),
        ((1, 11), .pdd (111 / 125) { m := 557, r := 0, t := 1 } 279 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i9_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w13_2 chain_13_P_i9_r3 = true := by
  decide +kernel

def chain_13_P_i9_r4 : WIntervalChainRat := {
  r := 4,
  X := 71182800 / 64429,
  Dcell := 1053,
  W_lo := 7 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 32799 / 100,
    cert := { m := 655, r := 49 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 89 / 2000, 127 / 2000, 147 / 2000, 181 / 2000, 209 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000],
        B' := 30829 / 100,
        cert := { m := 616, r := 29 / 50, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (119 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (93 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (57 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (44 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (257 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (1153 / 1000) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (39 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (6 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (62 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (21 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (103 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (427 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (32 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (94 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 255470000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 79 / 2000, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 44671 / 10000000, 29781 / 5000000, 9927 / 1250000, 105889 / 10000000, 70593 / 5000000, 23531 / 1250000],
        B' := 11487 / 40,
        cert := { m := 574, r := 7 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (69 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (9 / 8) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (31 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (223 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (153 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (203 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (183 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (301 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (108 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (148 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (82 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (27 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (31 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (13 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (543 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (447 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (177 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 9919300000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000],
        B' := 54613 / 200,
        cert := { m := 546, r := 13 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (99 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (23 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (371 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (89 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((8, 3), .pdd (139 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (249 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (359 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i9_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w13_2 chain_13_P_i9_r4 = true := by
  decide +kernel

def chain_13_P_i9_r5 : WIntervalChainRat := {
  r := 5,
  X := 919968400 / 32263,
  Dcell := 13609,
  W_lo := 7 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 32219 / 100,
    cert := { m := 644, r := 19 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 17 / 1000, 9 / 250, 101 / 2000, 67 / 1000, 351 / 4000, 181 / 2000],
        ds := [1207 / 10000000, 10351 / 10000000, 16387 / 5000000, 43699 / 10000000, 29133 / 5000000, 77689 / 10000000, 51793 / 5000000],
        B' := 29487 / 100,
        cert := { m := 589, r := 37 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .pdd (139 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (111 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (77 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (3 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (57 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (317 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (163 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (281 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (17 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (67 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (53 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (457 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (333 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 16221000000000000000000,
      nextRow := {
        Rs := [1 / 100, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000],
        ds := [3999 / 10000000, 26799 / 10000000, 4657 / 1250000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000],
        B' := 27221 / 100,
        cert := { m := 544, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (27 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (173 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (203 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (249 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (94 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (129 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (33 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (126 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (727 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (999 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (64 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (37 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (15) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (108 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i9_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w13_2 chain_13_P_i9_r5 = true := by
  decide +kernel

def chain_13_P_i9_r6 : WIntervalChainRat := {
  r := 6,
  X := 231273120 / 359,
  Dcell := 153954,
  W_lo := 7 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15589 / 50,
    cert := { m := 623, r := 14 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 13 / 500, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000],
        ds := [1207 / 10000000, 25829 / 10000000, 20509 / 5000000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000],
        B' := 10903 / 40,
        cert := { m := 545, r := 3 / 20, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (11 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (34 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (131 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (91 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (89 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (273 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (377 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (489 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (193 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (69 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (132 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (731 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (173 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (31 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (947 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_P_i9_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w13_2 chain_13_P_i9_r6 = true := by
  decide +kernel

def chain_13_P_i9_r7 : WIntervalChainRat := {
  r := 7,
  X := 10413471575 / 516,
  Dcell := 2464727,
  W_lo := 7 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 7499 / 25,
    cert := { m := 599, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [13 / 1000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000],
        ds := [27 / 40000, 601 / 250000, 149 / 40000, 2757 / 500000, 77 / 10000],
        B' := 12771 / 50,
        cert := { m := 510, r := 21 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .pdd (61 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 9), .pdd (97 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (227 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (29 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (91 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (449 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (301 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (151 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 }),
        ((5, 5), .pdd (117 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (87 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (117 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i9_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w13_2 chain_13_P_i9_r7 = true := by
  decide +kernel

def chain_13_P_i9_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 7 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 80, 111 / 4000, 33 / 800, 111 / 2000],
        ds := [39 / 62500, 491 / 200000, 149 / 40000, 2757 / 500000],
        B' := 26409 / 100,
        cert := { m := 528, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (109 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 553, r := 0, t := 1 }),
        ((2, 9), .pdd (48 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 553, r := 0, t := 1 }),
        ((3, 7), .pdd (57 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (179 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (43 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 553, r := 0, t := 1 }),
        ((4, 6), .pdd (22 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (591 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (371 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 553, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_P_i9_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_P facsBase13
      B_tgt_thirteen_W_P (some B_mid2_thirteen_W_P) caps_13_w13_2 chain_13_P_i9_r8 = true := by
  decide +kernel

private def Wlo_13_P (iv : Fin 10) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | 1 => 5 / 4
  | 2 => 23 / 16
  | 3 => 13 / 8
  | 4 => 29 / 16
  | 5 => 2
  | 6 => 35 / 16
  | 7 => 19 / 8
  | 8 => 11 / 4
  | _ => 7 / 2

private def Whi_13_P (iv : Fin 10) : ℚ :=
  match iv.1 with
  | 0 => 5 / 4
  | 1 => 23 / 16
  | 2 => 13 / 8
  | 3 => 29 / 16
  | 4 => 2
  | 5 => 35 / 16
  | 6 => 19 / 8
  | 7 => 11 / 4
  | 8 => 7 / 2
  | _ => 13 / 2

private def capsOf_13_P (iv : Fin 10) : List ℚ :=
  match iv.1 with
  | 0 => caps_13_w5_4
  | 1 => caps_13_w23_16
  | 2 => caps_13_w13_8
  | 3 => caps_13_w29_16
  | 4 => caps_13_w2_1
  | 5 => caps_13_w35_16
  | 6 => caps_13_w19_8
  | 7 => caps_13_w11_4
  | 8 => caps_13_w7_2
  | _ => caps_13_w13_2

private def chainOf_13_P (iv : Fin 10) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | 0, 0 => chain_13_P_i0_r3
  | 0, 1 => chain_13_P_i0_r4
  | 0, 2 => chain_13_P_i0_r5
  | 0, 3 => chain_13_P_i0_r6
  | 0, 4 => chain_13_P_i0_r7
  | 0, _ => chain_13_P_i0_r8
  | 1, 0 => chain_13_P_i1_r3
  | 1, 1 => chain_13_P_i1_r4
  | 1, 2 => chain_13_P_i1_r5
  | 1, 3 => chain_13_P_i1_r6
  | 1, 4 => chain_13_P_i1_r7
  | 1, _ => chain_13_P_i1_r8
  | 2, 0 => chain_13_P_i2_r3
  | 2, 1 => chain_13_P_i2_r4
  | 2, 2 => chain_13_P_i2_r5
  | 2, 3 => chain_13_P_i2_r6
  | 2, 4 => chain_13_P_i2_r7
  | 2, _ => chain_13_P_i2_r8
  | 3, 0 => chain_13_P_i3_r3
  | 3, 1 => chain_13_P_i3_r4
  | 3, 2 => chain_13_P_i3_r5
  | 3, 3 => chain_13_P_i3_r6
  | 3, 4 => chain_13_P_i3_r7
  | 3, _ => chain_13_P_i3_r8
  | 4, 0 => chain_13_P_i4_r3
  | 4, 1 => chain_13_P_i4_r4
  | 4, 2 => chain_13_P_i4_r5
  | 4, 3 => chain_13_P_i4_r6
  | 4, 4 => chain_13_P_i4_r7
  | 4, _ => chain_13_P_i4_r8
  | 5, 0 => chain_13_P_i5_r3
  | 5, 1 => chain_13_P_i5_r4
  | 5, 2 => chain_13_P_i5_r5
  | 5, 3 => chain_13_P_i5_r6
  | 5, 4 => chain_13_P_i5_r7
  | 5, _ => chain_13_P_i5_r8
  | 6, 0 => chain_13_P_i6_r3
  | 6, 1 => chain_13_P_i6_r4
  | 6, 2 => chain_13_P_i6_r5
  | 6, 3 => chain_13_P_i6_r6
  | 6, 4 => chain_13_P_i6_r7
  | 6, _ => chain_13_P_i6_r8
  | 7, 0 => chain_13_P_i7_r3
  | 7, 1 => chain_13_P_i7_r4
  | 7, 2 => chain_13_P_i7_r5
  | 7, 3 => chain_13_P_i7_r6
  | 7, 4 => chain_13_P_i7_r7
  | 7, _ => chain_13_P_i7_r8
  | 8, 0 => chain_13_P_i8_r3
  | 8, 1 => chain_13_P_i8_r4
  | 8, 2 => chain_13_P_i8_r5
  | 8, 3 => chain_13_P_i8_r6
  | 8, 4 => chain_13_P_i8_r7
  | 8, _ => chain_13_P_i8_r8
  | _, 0 => chain_13_P_i9_r3
  | _, 1 => chain_13_P_i9_r4
  | _, 2 => chain_13_P_i9_r5
  | _, 3 => chain_13_P_i9_r6
  | _, 4 => chain_13_P_i9_r7
  | _, _ => chain_13_P_i9_r8

private def ivList_13_P : List (Fin 10) := List.finRange 10

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = 13` (`k = 14`):**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_thirteen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_thirteen_W_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 13 ((1 : ℝ) / (13 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_thirteen_W_P primes_thirteen_W_P
    277 0 0 1 modulus_thirteen_W_P primes_thirteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_thirteen_W_P.toFinset, q) = NQ_thirteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_thirteen_W_P_eq.symm)
  have hlog_ge : (B_tgt_thirteen_W_P : ℝ) ≤ Real.log ((360360 * NQ_thirteen_W_P : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v →
      360360 * NQ_thirteen_W_P ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_13_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 13) (M := 2048)
    (by omega) hprev
    (D := 360360) (N_Q := NQ_thirteen_W_P) (Q := primes_thirteen_W_P.toFinset) (facs := facsBase13)
    (tab := GcdShiftGen.dmaxTable 13) (Mn := StagedCellsLow.sharpM_13)
    (B_tgt := B_tgt_thirteen_W_P) (B_prior := (some B_mid2_thirteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_13_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_thirteen_W_P_m2 hprev hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_13_ok sharpM_13_bound_staged
    ivList_13_P Wlo_13_P Whi_13_P capsOf_13_P (fun _ => Fin 6) chainOf_13_P
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (5 / 4 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_13_P], by norm_num [Wlo_13_P]; linarith, by norm_num [Whi_13_P]; linarith⟩
    · push Not at h0
      by_cases h1 : w ≤ (23 / 16 : ℝ)
      · exact ⟨⟨1, by omega⟩, by simp [ivList_13_P], by norm_num [Wlo_13_P]; linarith, by norm_num [Whi_13_P]; linarith⟩
      · push Not at h1
        by_cases h2 : w ≤ (13 / 8 : ℝ)
        · exact ⟨⟨2, by omega⟩, by simp [ivList_13_P], by norm_num [Wlo_13_P]; linarith, by norm_num [Whi_13_P]; linarith⟩
        · push Not at h2
          by_cases h3 : w ≤ (29 / 16 : ℝ)
          · exact ⟨⟨3, by omega⟩, by simp [ivList_13_P], by norm_num [Wlo_13_P]; linarith, by norm_num [Whi_13_P]; linarith⟩
          · push Not at h3
            by_cases h4 : w ≤ (2 : ℝ)
            · exact ⟨⟨4, by omega⟩, by simp [ivList_13_P], by norm_num [Wlo_13_P]; linarith, by norm_num [Whi_13_P]; linarith⟩
            · push Not at h4
              by_cases h5 : w ≤ (35 / 16 : ℝ)
              · exact ⟨⟨5, by omega⟩, by simp [ivList_13_P], by norm_num [Wlo_13_P]; linarith, by norm_num [Whi_13_P]; linarith⟩
              · push Not at h5
                by_cases h6 : w ≤ (19 / 8 : ℝ)
                · exact ⟨⟨6, by omega⟩, by simp [ivList_13_P], by norm_num [Wlo_13_P]; linarith, by norm_num [Whi_13_P]; linarith⟩
                · push Not at h6
                  by_cases h7 : w ≤ (11 / 4 : ℝ)
                  · exact ⟨⟨7, by omega⟩, by simp [ivList_13_P], by norm_num [Wlo_13_P]; linarith, by norm_num [Whi_13_P]; linarith⟩
                  · push Not at h7
                    by_cases h8 : w ≤ (7 / 2 : ℝ)
                    · exact ⟨⟨8, by omega⟩, by simp [ivList_13_P], by norm_num [Wlo_13_P]; linarith, by norm_num [Whi_13_P]; linarith⟩
                    · push Not at h8
                      exact ⟨⟨9, by omega⟩, by simp [ivList_13_P], by norm_num [Wlo_13_P]; linarith, by norm_num [Whi_13_P]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk <;> interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
    have hδ : (3 : ℝ) ≤ rieszDelta 13 := by
      have h := LonelyRunner.rieszDelta_thirteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge3
      (n := 13) (r_hi := 8) (by omega) hδ
      scCap13 815730721 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap13 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap13 r a ≤ (chainOf_13_P iv ⟨r - 3, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap13 3 a ≤ 80 := scCap13_P_rowCap_3 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap13 4 a ≤ 1053 := scCap13_P_rowCap_4 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap13 5 a ≤ 13609 := scCap13_P_rowCap_5 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap13 6 a ≤ 153954 := scCap13_P_rowCap_6 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap13 7 a ≤ 2464727 := scCap13_P_rowCap_7 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap13 8 a ≤ 815730721 := scCap13_P_rowCap_8 a hra ha_le
          interval_cases ivk <;> exact hrow
      have hr_eq : (chainOf_13_P iv ⟨r - 3, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> interval_cases ivk <;> rfl
      refine ⟨⟨r - 3, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 13) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_13_P iv ⟨5, by omega⟩).r = 8 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      have hDc_eq : (chainOf_13_P iv ⟨5, by omega⟩).Dcell = 815730721 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 8),
          ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_13_P ⟨0, hiv⟩ ⟨0, hck⟩ = chain_13_P_i0_r3 from rfl]; dsimp only [chain_13_P_i0_r3]
        exact MultiRankShapeCert.schurW (by omega) (27279 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r3 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨0, hiv⟩ ⟨1, hck⟩ = chain_13_P_i0_r4 from rfl]; dsimp only [chain_13_P_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (20417 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨0, hiv⟩ ⟨2, hck⟩ = chain_13_P_i0_r5 from rfl]; dsimp only [chain_13_P_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨0, hiv⟩ ⟨3, hck⟩ = chain_13_P_i0_r6 from rfl]; dsimp only [chain_13_P_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨0, hiv⟩ ⟨4, hck⟩ = chain_13_P_i0_r7 from rfl]; dsimp only [chain_13_P_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨0, hiv⟩ ⟨5, hck⟩ = chain_13_P_i0_r8 from rfl]; dsimp only [chain_13_P_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_P ⟨1, hiv⟩ ⟨0, hck⟩ = chain_13_P_i1_r3 from rfl]; dsimp only [chain_13_P_i1_r3]
        exact MultiRankShapeCert.schurW (by omega) (27279 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r3 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨1, hiv⟩ ⟨1, hck⟩ = chain_13_P_i1_r4 from rfl]; dsimp only [chain_13_P_i1_r4]
        exact MultiRankShapeCert.schurW (by omega) (20417 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨1, hiv⟩ ⟨2, hck⟩ = chain_13_P_i1_r5 from rfl]; dsimp only [chain_13_P_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨1, hiv⟩ ⟨3, hck⟩ = chain_13_P_i1_r6 from rfl]; dsimp only [chain_13_P_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨1, hiv⟩ ⟨4, hck⟩ = chain_13_P_i1_r7 from rfl]; dsimp only [chain_13_P_i1_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨1, hiv⟩ ⟨5, hck⟩ = chain_13_P_i1_r8 from rfl]; dsimp only [chain_13_P_i1_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_P ⟨2, hiv⟩ ⟨0, hck⟩ = chain_13_P_i2_r3 from rfl]; dsimp only [chain_13_P_i2_r3]
        exact MultiRankShapeCert.schurW (by omega) (28417 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_13_r3_w23_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨2, hiv⟩ ⟨1, hck⟩ = chain_13_P_i2_r4 from rfl]; dsimp only [chain_13_P_i2_r4]
        exact MultiRankShapeCert.schurW (by omega) (20417 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨2, hiv⟩ ⟨2, hck⟩ = chain_13_P_i2_r5 from rfl]; dsimp only [chain_13_P_i2_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨2, hiv⟩ ⟨3, hck⟩ = chain_13_P_i2_r6 from rfl]; dsimp only [chain_13_P_i2_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨2, hiv⟩ ⟨4, hck⟩ = chain_13_P_i2_r7 from rfl]; dsimp only [chain_13_P_i2_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨2, hiv⟩ ⟨5, hck⟩ = chain_13_P_i2_r8 from rfl]; dsimp only [chain_13_P_i2_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_P ⟨3, hiv⟩ ⟨0, hck⟩ = chain_13_P_i3_r3 from rfl]; dsimp only [chain_13_P_i3_r3]
        exact MultiRankShapeCert.schurW (by omega) (32453 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_13_r3_w13_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨3, hiv⟩ ⟨1, hck⟩ = chain_13_P_i3_r4 from rfl]; dsimp only [chain_13_P_i3_r4]
        exact MultiRankShapeCert.schurW (by omega) (20417 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨3, hiv⟩ ⟨2, hck⟩ = chain_13_P_i3_r5 from rfl]; dsimp only [chain_13_P_i3_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨3, hiv⟩ ⟨3, hck⟩ = chain_13_P_i3_r6 from rfl]; dsimp only [chain_13_P_i3_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨3, hiv⟩ ⟨4, hck⟩ = chain_13_P_i3_r7 from rfl]; dsimp only [chain_13_P_i3_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨3, hiv⟩ ⟨5, hck⟩ = chain_13_P_i3_r8 from rfl]; dsimp only [chain_13_P_i3_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_P ⟨4, hiv⟩ ⟨0, hck⟩ = chain_13_P_i4_r3 from rfl]; dsimp only [chain_13_P_i4_r3]
        exact MultiRankShapeCert.directW (by omega) (7553 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r3_w29_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨4, hiv⟩ ⟨1, hck⟩ = chain_13_P_i4_r4 from rfl]; dsimp only [chain_13_P_i4_r4]
        exact MultiRankShapeCert.schurW (by omega) (5404 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_13_r4_w29_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨4, hiv⟩ ⟨2, hck⟩ = chain_13_P_i4_r5 from rfl]; dsimp only [chain_13_P_i4_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨4, hiv⟩ ⟨3, hck⟩ = chain_13_P_i4_r6 from rfl]; dsimp only [chain_13_P_i4_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨4, hiv⟩ ⟨4, hck⟩ = chain_13_P_i4_r7 from rfl]; dsimp only [chain_13_P_i4_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨4, hiv⟩ ⟨5, hck⟩ = chain_13_P_i4_r8 from rfl]; dsimp only [chain_13_P_i4_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_P ⟨5, hiv⟩ ⟨0, hck⟩ = chain_13_P_i5_r3 from rfl]; dsimp only [chain_13_P_i5_r3]
        exact MultiRankShapeCert.directW (by omega) (22193 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r3_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨5, hiv⟩ ⟨1, hck⟩ = chain_13_P_i5_r4 from rfl]; dsimp only [chain_13_P_i5_r4]
        exact MultiRankShapeCert.schurW (by omega) (24129 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_13_r4_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨5, hiv⟩ ⟨2, hck⟩ = chain_13_P_i5_r5 from rfl]; dsimp only [chain_13_P_i5_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨5, hiv⟩ ⟨3, hck⟩ = chain_13_P_i5_r6 from rfl]; dsimp only [chain_13_P_i5_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨5, hiv⟩ ⟨4, hck⟩ = chain_13_P_i5_r7 from rfl]; dsimp only [chain_13_P_i5_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨5, hiv⟩ ⟨5, hck⟩ = chain_13_P_i5_r8 from rfl]; dsimp only [chain_13_P_i5_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_P ⟨6, hiv⟩ ⟨0, hck⟩ = chain_13_P_i6_r3 from rfl]; dsimp only [chain_13_P_i6_r3]
        exact MultiRankShapeCert.directW (by omega) (51707 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r3_w35_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨6, hiv⟩ ⟨1, hck⟩ = chain_13_P_i6_r4 from rfl]; dsimp only [chain_13_P_i6_r4]
        exact MultiRankShapeCert.schurW (by omega) (26693 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_13_r4_w35_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨6, hiv⟩ ⟨2, hck⟩ = chain_13_P_i6_r5 from rfl]; dsimp only [chain_13_P_i6_r5]
        exact MultiRankShapeCert.schurW (by omega) (7881 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_13_r5_w35_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨6, hiv⟩ ⟨3, hck⟩ = chain_13_P_i6_r6 from rfl]; dsimp only [chain_13_P_i6_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨6, hiv⟩ ⟨4, hck⟩ = chain_13_P_i6_r7 from rfl]; dsimp only [chain_13_P_i6_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨6, hiv⟩ ⟨5, hck⟩ = chain_13_P_i6_r8 from rfl]; dsimp only [chain_13_P_i6_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_P ⟨7, hiv⟩ ⟨0, hck⟩ = chain_13_P_i7_r3 from rfl]; dsimp only [chain_13_P_i7_r3]
        exact MultiRankShapeCert.directW (by omega) (11959 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r3_w19_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨7, hiv⟩ ⟨1, hck⟩ = chain_13_P_i7_r4 from rfl]; dsimp only [chain_13_P_i7_r4]
        exact MultiRankShapeCert.directW (by omega) (14971 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r4_w19_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨7, hiv⟩ ⟨2, hck⟩ = chain_13_P_i7_r5 from rfl]; dsimp only [chain_13_P_i7_r5]
        exact MultiRankShapeCert.schurW (by omega) (8649 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_13_r5_w19_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨7, hiv⟩ ⟨3, hck⟩ = chain_13_P_i7_r6 from rfl]; dsimp only [chain_13_P_i7_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨7, hiv⟩ ⟨4, hck⟩ = chain_13_P_i7_r7 from rfl]; dsimp only [chain_13_P_i7_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨7, hiv⟩ ⟨5, hck⟩ = chain_13_P_i7_r8 from rfl]; dsimp only [chain_13_P_i7_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_P ⟨8, hiv⟩ ⟨0, hck⟩ = chain_13_P_i8_r3 from rfl]; dsimp only [chain_13_P_i8_r3]
        exact MultiRankShapeCert.directW (by omega) (1571 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r3_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨8, hiv⟩ ⟨1, hck⟩ = chain_13_P_i8_r4 from rfl]; dsimp only [chain_13_P_i8_r4]
        exact MultiRankShapeCert.directW (by omega) (19667 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r4_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨8, hiv⟩ ⟨2, hck⟩ = chain_13_P_i8_r5 from rfl]; dsimp only [chain_13_P_i8_r5]
        exact MultiRankShapeCert.directW (by omega) (4924 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r5_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨8, hiv⟩ ⟨3, hck⟩ = chain_13_P_i8_r6 from rfl]; dsimp only [chain_13_P_i8_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨8, hiv⟩ ⟨4, hck⟩ = chain_13_P_i8_r7 from rfl]; dsimp only [chain_13_P_i8_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨8, hiv⟩ ⟨5, hck⟩ = chain_13_P_i8_r8 from rfl]; dsimp only [chain_13_P_i8_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_P ⟨9, hiv⟩ ⟨0, hck⟩ = chain_13_P_i9_r3 from rfl]; dsimp only [chain_13_P_i9_r3]
        exact MultiRankShapeCert.directW (by omega) (25733 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r3_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨9, hiv⟩ ⟨1, hck⟩ = chain_13_P_i9_r4 from rfl]; dsimp only [chain_13_P_i9_r4]
        exact MultiRankShapeCert.directW (by omega) (64429 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r4_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨9, hiv⟩ ⟨2, hck⟩ = chain_13_P_i9_r5 from rfl]; dsimp only [chain_13_P_i9_r5]
        exact MultiRankShapeCert.directW (by omega) (32263 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r5_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨9, hiv⟩ ⟨3, hck⟩ = chain_13_P_i9_r6 from rfl]; dsimp only [chain_13_P_i9_r6]
        exact MultiRankShapeCert.directW (by omega) (3231 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r6_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨9, hiv⟩ ⟨4, hck⟩ = chain_13_P_i9_r7 from rfl]; dsimp only [chain_13_P_i9_r7]
        exact MultiRankShapeCert.directW (by omega) (2064 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r7_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_P ⟨9, hiv⟩ ⟨5, hck⟩ = chain_13_P_i9_r8 from rfl]; dsimp only [chain_13_P_i9_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w5_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_P, caps_13_w5_4] using hRle) (by simpa [capsOf_13_P, caps_13_w5_4] using hcap_ne) s hs
      simpa [Whi_13_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w23_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_P, caps_13_w23_16] using hRle) (by simpa [capsOf_13_P, caps_13_w23_16] using hcap_ne) s hs
      simpa [Whi_13_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w13_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_P, caps_13_w13_8] using hRle) (by simpa [capsOf_13_P, caps_13_w13_8] using hcap_ne) s hs
      simpa [Whi_13_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w29_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_P, caps_13_w29_16] using hRle) (by simpa [capsOf_13_P, caps_13_w29_16] using hcap_ne) s hs
      simpa [Whi_13_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w2_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_P, caps_13_w2_1] using hRle) (by simpa [capsOf_13_P, caps_13_w2_1] using hcap_ne) s hs
      simpa [Whi_13_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w35_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_P, caps_13_w35_16] using hRle) (by simpa [capsOf_13_P, caps_13_w35_16] using hcap_ne) s hs
      simpa [Whi_13_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w19_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_P, caps_13_w19_8] using hRle) (by simpa [capsOf_13_P, caps_13_w19_8] using hcap_ne) s hs
      simpa [Whi_13_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w11_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_P, caps_13_w11_4] using hRle) (by simpa [capsOf_13_P, caps_13_w11_4] using hcap_ne) s hs
      simpa [Whi_13_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w7_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_P, caps_13_w7_2] using hRle) (by simpa [capsOf_13_P, caps_13_w7_2] using hcap_ne) s hs
      simpa [Whi_13_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w13_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_P, caps_13_w13_2] using hRle) (by simpa [capsOf_13_P, caps_13_w13_2] using hcap_ne) s hs
      simpa [Whi_13_P] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_13_P_i0_r3_ok
      · exact chain_13_P_i0_r4_ok
      · exact chain_13_P_i0_r5_ok
      · exact chain_13_P_i0_r6_ok
      · exact chain_13_P_i0_r7_ok
      · exact chain_13_P_i0_r8_ok
    · interval_cases ck
      · exact chain_13_P_i1_r3_ok
      · exact chain_13_P_i1_r4_ok
      · exact chain_13_P_i1_r5_ok
      · exact chain_13_P_i1_r6_ok
      · exact chain_13_P_i1_r7_ok
      · exact chain_13_P_i1_r8_ok
    · interval_cases ck
      · exact chain_13_P_i2_r3_ok
      · exact chain_13_P_i2_r4_ok
      · exact chain_13_P_i2_r5_ok
      · exact chain_13_P_i2_r6_ok
      · exact chain_13_P_i2_r7_ok
      · exact chain_13_P_i2_r8_ok
    · interval_cases ck
      · exact chain_13_P_i3_r3_ok
      · exact chain_13_P_i3_r4_ok
      · exact chain_13_P_i3_r5_ok
      · exact chain_13_P_i3_r6_ok
      · exact chain_13_P_i3_r7_ok
      · exact chain_13_P_i3_r8_ok
    · interval_cases ck
      · exact chain_13_P_i4_r3_ok
      · exact chain_13_P_i4_r4_ok
      · exact chain_13_P_i4_r5_ok
      · exact chain_13_P_i4_r6_ok
      · exact chain_13_P_i4_r7_ok
      · exact chain_13_P_i4_r8_ok
    · interval_cases ck
      · exact chain_13_P_i5_r3_ok
      · exact chain_13_P_i5_r4_ok
      · exact chain_13_P_i5_r5_ok
      · exact chain_13_P_i5_r6_ok
      · exact chain_13_P_i5_r7_ok
      · exact chain_13_P_i5_r8_ok
    · interval_cases ck
      · exact chain_13_P_i6_r3_ok
      · exact chain_13_P_i6_r4_ok
      · exact chain_13_P_i6_r5_ok
      · exact chain_13_P_i6_r6_ok
      · exact chain_13_P_i6_r7_ok
      · exact chain_13_P_i6_r8_ok
    · interval_cases ck
      · exact chain_13_P_i7_r3_ok
      · exact chain_13_P_i7_r4_ok
      · exact chain_13_P_i7_r5_ok
      · exact chain_13_P_i7_r6_ok
      · exact chain_13_P_i7_r7_ok
      · exact chain_13_P_i7_r8_ok
    · interval_cases ck
      · exact chain_13_P_i8_r3_ok
      · exact chain_13_P_i8_r4_ok
      · exact chain_13_P_i8_r5_ok
      · exact chain_13_P_i8_r6_ok
      · exact chain_13_P_i8_r7_ok
      · exact chain_13_P_i8_r8_ok
    · interval_cases ck
      · exact chain_13_P_i9_r3_ok
      · exact chain_13_P_i9_r4_ok
      · exact chain_13_P_i9_r5_ok
      · exact chain_13_P_i9_r6_ok
      · exact chain_13_P_i9_r7_ok
      · exact chain_13_P_i9_r8_ok

/-! ## §4  Track `G` (`GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13`, `48` primes, `B_tgt = 275.5000`) -/

/-- Combined Track `G` relation-rank partition for `n = 13` (`k = 14`):
merges `GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13` (for cells present in `GenumCapsLow.genumCaps13`,
automatically eliminating `maxg = 0` cells) with `RelationCaps*.rankR_det_le_scCap13` (for all other cells),
plus sharp odd-weight Hadamard overflow `≤ (13) ^ 8` for `R > 8`. -/
private def effCapG_13 (r a : ℕ) : ℕ :=
  match GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 r a with
  | some m => min (scCap13 r a) m
  | none => scCap13 r a

private theorem exists_dual_basis_genum_13
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13)
    {v : Fin 13 → ℕ} (hv : IsCounterexample v) :
    (∃ (r a : ℕ) (h : Fin r → Fin 13 → ℤ),
      3 ≤ r ∧ r ≤ 8 ∧ r + 1 ≤ a ∧ a ≤ 13 ∧ 0 < effCapG_13 r a ∧
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r, ∑ s : Fin 13, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (effCapG_13 r a : ℝ)) ∨
    (∃ (h : Fin 8 → Fin 13 → ℤ),
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin 8, ∑ s : Fin 13, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ ((815730721 : ℕ) : ℝ)) := by
  classical
  have hv_inj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hδ_lo : (3 : ℝ) ≤ rieszDelta 13 := by
    have h := LonelyRunner.rieszDelta_thirteen_ge; push_cast at h; linarith
  have hδ_pos : 0 < rieszDelta 13 := by linarith
  obtain ⟨R, h_raw, _, hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ := exists_greedy_odd_basis v
  have hriesz_orig := riesz_odd_sub_even_gt_delta (by omega : 2 ≤ 13) hv.1 hv.2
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
        (rieszDelta 13 + (l1Weight h : ℝ)) / (2 : ℝ) ^ l1Weight h :=
      Finset.sum_nonneg fun h _ => div_nonneg (by positivity) (by positivity)
    linarith
  let U : Submodule ℚ (Fin 13 → ℚ) := Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k))
  let S : Finset (Fin 13) := Finset.univ.filter fun s : Fin 13 => ∃ k : Fin R, h_raw k s ≠ 0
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
  · by_cases hle : R ≤ 8
    · left
      let emb : Fin S.card ↪o Fin 13 := S.orderEmbOfFin rfl
      let v_sub : Fin S.card → ℕ := fun i => v (emb i)
      let h_sub : Fin R → Fin S.card → ℤ := fun k i => h_raw k (emb i)
      have hraw_zero_out : ∀ (k : Fin R) (s : Fin 13), s ∉ S → h_raw k s = 0 := by
        intro k s hs; by_contra hne; exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨k, hne⟩⟩)
      have hspan_zero_out : ∀ {x : Fin 13 → ℤ}, vecQ x ∈ U → ∀ s ∉ S, x s = 0 := by
        intro x hx s hs
        have hq : vecQ x s = 0 := by
          refine Submodule.span_induction (p := fun y _ => y s = 0) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨k, rfl⟩; simp [vecQ, hraw_zero_out k s hs]
          · simp
          · intro y₁ y₂ _ _ h1 h2; simp [h1, h2]
          · intro c y _ hy; simp [hy]
        exact Int.cast_eq_zero.mp hq
      have hO_zero_out : ∀ {x : Fin 13 → ℤ},
          x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) → ∀ s ∉ S, x s = 0 :=
        fun hx => hspan_zero_out (hh_span _ hx)
      have hext_restrict : ∀ {x : Fin 13 → ℤ}, (∀ s ∉ S, x s = 0) →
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
      have ha_le : S.card ≤ 13 := (Finset.card_le_univ S).trans (by simp)
      -- First obtain `scCap` bound via support restriction
      have hodd_sum_eq :
          ∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 13 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
          ∑ y ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 13 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y := by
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
            (rieszDelta 13 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y ≤
          ∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
            (rieszDelta 13 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
        let imgE := ((ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))).image (extendFromSupport S rfl)
        have hsubE : imgE ⊆ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨hext_mem_ter.mp hy.1, ?_, by rw [extendFromSupport_l1Weight]; exact hy.2.2⟩
          intro h0; apply hy.2.1; rw [← hrestrict_ext y, h0]; rfl
        have hEq_img :
            ∑ y ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 13 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y =
            ∑ x ∈ imgE, (rieszDelta 13 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
          rw [Finset.sum_image (fun y₁ _ y₂ _ h => by rw [← hrestrict_ext y₁, ← hrestrict_ext y₂, h])]
          exact Finset.sum_congr rfl fun y _ => by rw [extendFromSupport_l1Weight]
        rw [hEq_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubE fun x _ _ => div_nonneg (by positivity) (by positivity)
      have hriesz_sub :
          rieszDelta 13 <
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
              (rieszDelta 13 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 13 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by linarith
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
      obtain ⟨b_sc, hb_sc_li, hb_sc_v, _, hb_sc_det⟩ := rankR_det_le_scCap13 (by omega) (by omega) hRa ha_le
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
      have hsc_pos : 0 < scCap13 R S.card := by
        have hposR : (0 : ℝ) < (scCap13 R S.card : ℝ) :=
          lt_of_lt_of_le (gramMat_det_pos_of_linearIndependent hb_sc_li) hb_sc_det
        exact_mod_cast hposR
      -- Now combine with `GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 R S.card`!
      cases hopt : GenumCaps.cellMaxg? GenumCapsLow.genumCaps13 R S.card with
      | none =>
        refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
          by omega, hle, hRa, ha_le, by simpa [effCapG_13, hopt] using hsc_pos,
          hext_sc.1, hext_sc.2.1, ?_⟩
        simpa [effCapG_13, hopt] using hext_sc.2.2.2.1.trans_le hb_sc_det
      | some m_g =>
        have hmem := GenumCaps.mem_of_cellMaxg?_eq_some hopt
        have hsupp_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k)))).card = S.card :=
          congrArg Finset.card hS_eq_supp
        obtain ⟨hm_ne0, b_g, hb_g_li, hb_g_v, _, hb_g_det⟩ :=
          hgenum v hv.1 hv_inj hv.2 ⟨R, S.card, m_g⟩ hmem h_raw
            ⟨hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ hsupp_card
        have hm_pos : 0 < m_g := Nat.pos_of_ne_zero hm_ne0
        have heff_pos : 0 < effCapG_13 R S.card := by
          simp only [effCapG_13, hopt]; exact lt_min hsc_pos hm_pos
        by_cases hcmp : scCap13 R S.card ≤ m_g
        · refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
            by omega, hle, hRa, ha_le, heff_pos, hext_sc.1, hext_sc.2.1, ?_⟩
          have hmin : effCapG_13 R S.card = scCap13 R S.card := by
            simp [effCapG_13, hopt, Nat.min_eq_left hcmp]
          rw [hmin]; exact hext_sc.2.2.2.1.trans_le hb_sc_det
        · refine ⟨R, S.card, b_g, by omega, hle, hRa, ha_le, heff_pos, hb_g_li, hb_g_v, ?_⟩
          have hmin : effCapG_13 R S.card = m_g := by
            simp [effCapG_13, hopt, Nat.min_eq_right (Nat.le_of_not_ge hcmp)]
          rw [hmin, ← gramMat_eq_mul_transpose (fun k s => (b_g k s : ℝ))]
          exact hb_g_det
    · right
      let b_tr : Fin 8 → Fin 13 → ℤ := fun k => h_raw ⟨k.1, by omega⟩
      have hb_liQ : LinearIndependent ℚ (fun k : Fin 8 => vecQ (b_tr k)) :=
        hh_li.comp (fun k : Fin 8 => (⟨k.1, by omega⟩ : Fin R))
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      have hb_liR : LinearIndependent ℝ (fun k : Fin 8 => vecR (b_tr k)) :=
        linearIndependent_real_of_rat hb_liQ
      have hb_v : ∀ k : Fin 8, ∑ s : Fin 13, b_tr k s * (v s : ℤ) = 0 :=
        fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).2
      have hdet_tr : (gramMat (fun k : Fin 8 => vecR (b_tr k))).det ≤ ((815730721 : ℕ) : ℝ) := by
        have hhad := gramMat_det_le_prod_normSq (fun k : Fin 8 => vecR (b_tr k))
        have hterm : ∀ k : Fin 8, normSq (vecR (b_tr k)) ≤ (13 : ℝ) := fun k => by
          have hkO := Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)
          have htern := (mem_ternaryRels.mp hkO.1).1
          have hns_eq : normSq (vecR (b_tr k)) = (l1Weight (b_tr k) : ℝ) := by
            unfold normSq l1Weight vecR
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rcases htern s with hs | hs | hs <;> simp [b_tr, hs]
          rw [hns_eq]
          have hle_n : l1Weight (b_tr k) ≤ 13 := by
            unfold l1Weight
            calc ∑ s : Fin 13, (b_tr k s).natAbs
                ≤ ∑ _s : Fin 13, 1 := Finset.sum_le_sum fun s _ => by
                    rcases htern s with hs | hs | hs <;> simp [b_tr, hs]
              _ = 13 := by simp
          have hodd : l1Weight (b_tr k) % 2 = 1 := Nat.odd_iff.mp hkO.2
          exact_mod_cast (by omega : l1Weight (b_tr k) ≤ 13)
        have hprod : ∏ k : Fin 8, normSq (vecR (b_tr k)) ≤ ((815730721 : ℕ) : ℝ) := by
          calc ∏ k : Fin 8, normSq (vecR (b_tr k))
              ≤ ∏ _k : Fin 8, (13 : ℝ) :=
                prod_le_prod_nonneg Finset.univ (fun k _ => normSq_nonneg _) (fun k _ => hterm k)
            _ = ((815730721 : ℕ) : ℝ) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
        exact hhad.trans hprod
      refine ⟨b_tr, hb_liR, hb_v, ?_⟩
      rw [← gramMat_eq_mul_transpose (fun k s => (b_tr k s : ℝ))]
      exact hdet_tr


private theorem effCapG_13_rowCap_3 : ∀ a, 4 ≤ a → a ≤ 13 → effCapG_13 3 a ≤ 63 := by
  decide +kernel
private theorem effCapG_13_rowCap_4 : ∀ a, 5 ≤ a → a ≤ 13 → effCapG_13 4 a ≤ 1053 := by
  decide +kernel
private theorem effCapG_13_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 13 → effCapG_13 5 a ≤ 13609 := by
  decide +kernel
private theorem effCapG_13_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 13 → effCapG_13 6 a ≤ 153954 := by
  decide +kernel
private theorem effCapG_13_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 13 → effCapG_13 7 a ≤ 2464727 := by
  decide +kernel
private theorem effCapG_13_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 13 → effCapG_13 8 a ≤ 815730721 := by
  decide +kernel

def B_tgt_thirteen_W_G : ℚ := 551 / 2
def primes_thirteen_W_G : List ℕ := [
  131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
  223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 383, 389, 401, 409, 419
]
def NQ_thirteen_W_G : ℕ := 11571626718249506677005125330428587727093999909403376779828141538595024136424428471967531900126131536757753213263741
def modulus_thirteen_W_G : ℕ := 4169951404188392226125566964073245873335593807352600856378869084848102897801907044158219795529452760586023947931721706760

theorem primes_thirteen_W_G_primeCert_ok :
    StagedCells.checkPrimeCert 360360 B_tgt_thirteen_W_G primes_thirteen_W_G
      276 0 0 1 modulus_thirteen_W_G = true := by
  decide +kernel

private theorem mod_thirteen_W_G_eq : 360360 * NQ_thirteen_W_G = modulus_thirteen_W_G := by
  decide +kernel

def B_mid0_thirteen_W_G : ℚ := 300

def chain_13_G_m0_r0 : WIntervalChainRat := {
  r := 0,
  X := 338 / 401,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
    B' := 33981 / 100,
    cert := { m := 679, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 40555000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 1 / 50, 3 / 80, 101 / 2000, 131 / 2000, 1 / 14, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 6081 / 10000000, 8709 / 10000000, 14507 / 5000000, 19343 / 5000000, 25791 / 5000000, 68777 / 10000000, 79357 / 5000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 33521 / 100,
        cert := { m := 670, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 600, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 600, r := 0, t := 1 }),
        ((4, 8), .pdd (10800) { m := 679, r := 0, t := 1 } 340 0 0 1),
        ((4, 9), .dmax { m := 600, r := 0, t := 1 }),
        ((5, 7), .pdd (57100) { m := 679, r := 0, t := 1 } 340 0 0 1),
        ((5, 8), .pdd (21800) { m := 679, r := 0, t := 1 } 340 0 0 1),
        ((6, 6), .pdd (406000) { m := 679, r := 3 / 5, t := 4 } 340 2 95 1000),
        ((6, 7), .pdd (105000) { m := 679, r := 0, t := 1 } 340 0 0 1)
      ]
    },
    {
      lamPrev := 19988000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 47 / 2000, 3 / 80, 101 / 2000, 67 / 1000, 37 / 500, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 6081 / 10000000, 7399 / 5000000, 30383 / 10000000, 40511 / 10000000, 10803 / 2000000, 3601 / 500000, 143757 / 10000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 33121 / 100,
        cert := { m := 662, r := 21 / 50, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (1820) { m := 670, r := 0, t := 1 } 336 4 19 100),
        ((3, 10), .dmax { m := 600, r := 0, t := 1 }),
        ((6, 6), .pdd (213000) { m := 670, r := 0, t := 1 } 336 0 0 1),
        ((6, 7), .pdd (60800) { m := 670, r := 0, t := 1 } 336 0 0 1),
        ((7, 5), .pdd (3270000) { m := 670, r := 2 / 5, t := 2 } 336 8 98 1000),
        ((7, 6), .pdd (494000) { m := 670, r := 0, t := 1 } 336 0 0 1)
      ]
    },
    {
      lamPrev := 10801000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 29 / 2000, 7 / 250, 3 / 80, 101 / 2000, 67 / 1000, 171 / 2000, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 7201 / 10000000, 41 / 20000, 13667 / 5000000, 9151 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 16369 / 50,
        cert := { m := 654, r := 19 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .dmax { m := 600, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 1 }),
        ((3, 9), .pdd (1100) { m := 662, r := 2 / 5, t := 2 } 332 8 98 1000),
        ((3, 10), .dmax { m := 600, r := 0, t := 1 }),
        ((7, 5), .pdd (1200000) { m := 662, r := 2 / 5, t := 2 } 332 16 49 1000),
        ((7, 6), .pdd (206000) { m := 662, r := 0, t := 1 } 332 0 0 1)
      ]
    },
    {
      lamPrev := 5989800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 7 / 400, 7 / 250, 87 / 2000, 117 / 2000, 67 / 1000, 181 / 2000, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 11041 / 10000000, 4777 / 2500000, 34371 / 10000000, 45829 / 10000000, 30553 / 5000000, 3259 / 400000, 54317 / 5000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 8107 / 25,
        cert := { m := 648, r := 14 / 25, t := 8 }
      },
      closures := [
        ((2, 10), .dmax { m := 600, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 1 }),
        ((4, 7), .pdd (5980) { m := 654, r := 7 / 10, t := 2 } 328 4 155 1000),
        ((4, 8), .pdd (2770) { m := 654, r := 0, t := 1 } 328 0 0 1),
        ((4, 9), .dmax { m := 600, r := 0, t := 1 }),
        ((5, 6), .pdd (34000) { m := 654, r := 7 / 10, t := 4 } 328 4 155 1000),
        ((5, 7), .pdd (11500) { m := 654, r := 0, t := 1 } 328 0 0 1),
        ((5, 8), .dmax { m := 600, r := 0, t := 1 }),
        ((7, 5), .pdd (560000) { m := 654, r := 0, t := 1 } 328 0 0 1),
        ((7, 6), .pdd (109000) { m := 654, r := 0, t := 1 } 328 0 0 1)
      ]
    },
    {
      lamPrev := 3722200000000000000000000,
      nextRow := {
        Rs := [3 / 500, 1 / 50, 7 / 250, 99 / 2000, 33 / 500, 71 / 1000, 181 / 2000, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1439 / 10000000, 12821 / 10000000, 3419 / 2000000, 34371 / 10000000, 45829 / 10000000, 30553 / 5000000, 3259 / 400000, 54317 / 5000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 32289 / 100,
        cert := { m := 645, r := 39 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 600, r := 0, t := 1 }),
        ((2, 10), .dmax { m := 600, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 1 }),
        ((4, 7), .pdd (3570) { m := 648, r := 1 / 2, t := 2 } 325 8 9 100),
        ((4, 8), .pdd (1730) { m := 648, r := 0, t := 1 } 325 0 0 1),
        ((4, 9), .dmax { m := 600, r := 0, t := 1 }),
        ((5, 6), .pdd (18400) { m := 648, r := 1 / 2, t := 2 } 325 4 18 100),
        ((5, 7), .pdd (6650) { m := 648, r := 0, t := 1 } 325 0 0 1),
        ((5, 8), .dmax { m := 600, r := 0, t := 1 }),
        ((6, 5), .pdd (211000) { m := 648, r := 1 / 2, t := 4 } 325 32 225 10000),
        ((6, 6), .pdd (45500) { m := 648, r := 0, t := 1 } 325 0 0 1),
        ((6, 7), .pdd (16500) { m := 648, r := 0, t := 1 } 325 0 0 1)
      ]
    },
    {
      lamPrev := 3005200000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 1 / 50, 29 / 1000, 101 / 2000, 67 / 1000, 3 / 40, 181 / 2000, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1689 / 10000000, 13691 / 10000000, 3651 / 2000000, 17067 / 5000000, 45513 / 10000000, 12137 / 2000000, 40457 / 5000000, 53943 / 5000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 16061 / 50,
        cert := { m := 642, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 600, r := 0, t := 1 }),
        ((3, 8), .pdd (906) { m := 645, r := 7 / 10, t := 4 } 323 1 1 10),
        ((3, 9), .dmax { m := 600, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 600, r := 0, t := 1 }),
        ((4, 7), .pdd (2980) { m := 645, r := 0, t := 1 } 323 0 0 1),
        ((4, 8), .pdd (1480) { m := 645, r := 0, t := 1 } 323 0 0 1),
        ((4, 9), .dmax { m := 600, r := 0, t := 1 }),
        ((5, 6), .pdd (14900) { m := 645, r := 0, t := 1 } 323 0 0 1),
        ((5, 7), .pdd (5570) { m := 645, r := 0, t := 1 } 323 0 0 1),
        ((5, 8), .dmax { m := 600, r := 0, t := 1 }),
        ((6, 5), .pdd (150000) { m := 645, r := 39 / 50, t := 2 } 323 1 1 10),
        ((6, 6), .pdd (33900) { m := 645, r := 0, t := 1 } 323 0 0 1),
        ((6, 7), .pdd (12600) { m := 645, r := 0, t := 1 } 323 0 0 1)
      ]
    },
    {
      lamPrev := 2324300000000000000000000,
      nextRow := {
        Rs := [3 / 400, 1 / 50, 31 / 1000, 101 / 2000, 67 / 1000, 161 / 2000, 181 / 2000, 203 / 2000, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [2249 / 10000000, 3437 / 2500000, 22437 / 10000000, 9687 / 2500000, 3229 / 625000, 34443 / 5000000, 11481 / 1250000, 3827 / 312500, 249109 / 10000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 6301 / 20,
        cert := { m := 630, r := 1 / 10, t := 2 }
      },
      closures := [
        ((1, 12), .dmax { m := 600, r := 0, t := 1 }),
        ((3, 8), .pdd (723) { m := 642, r := 0, t := 1 } 322 4 19 100),
        ((3, 9), .dmax { m := 600, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 600, r := 0, t := 1 }),
        ((6, 5), .pdd (98700) { m := 642, r := 2 / 5, t := 2 } 322 16 48 1000),
        ((6, 6), .pdd (23500) { m := 642, r := 0, t := 1 } 322 0 0 1),
        ((6, 7), .pdd (9080) { m := 642, r := 0, t := 1 } 322 0 0 1),
        ((8, 4), .pdd (4540000) { m := 642, r := 11 / 25, t := 2 } 322 32 243 10000),
        ((8, 5), .pdd (407000) { m := 642, r := 0, t := 1 } 322 0 0 1)
      ]
    },
    {
      lamPrev := 898820000000000000000000,
      nextRow := {
        Rs := [1 / 125, 1 / 50, 3 / 80, 101 / 2000, 67 / 1000, 351 / 4000, 23 / 250, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [2559 / 10000000, 6719 / 5000000, 16563 / 5000000, 44169 / 10000000, 58893 / 10000000, 3141 / 400000, 104701 / 10000000, 69801 / 5000000, 23267 / 1250000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 15473 / 50,
        cert := { m := 618, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 600, r := 0, t := 1 }),
        ((3, 8), .pdd (334) { m := 630, r := 0, t := 1 } 316 1 9 10),
        ((3, 9), .dmax { m := 600, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 600, r := 0, t := 1 }),
        ((6, 5), .pdd (30200) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((6, 6), .pdd (8790) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((6, 7), .pdd (3890) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((7, 4), .pdd (579000) { m := 630, r := 1 / 10, t := 2 } 316 64 148 10000),
        ((7, 5), .pdd (72500) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((7, 6), .pdd (21100) { m := 630, r := 0, t := 1 } 316 0 0 1),
        ((8, 4), .pdd (651000) { m := 630, r := 0, t := 1 } 316 1 9 10),
        ((8, 5), .pdd (81600) { m := 630, r := 0, t := 1 } 316 0 0 1)
      ]
    },
    {
      lamPrev := 380600000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 1 / 50, 81 / 2000, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [3239 / 10000000, 6379 / 5000000, 16563 / 5000000, 44169 / 10000000, 58893 / 10000000, 3141 / 400000, 104701 / 10000000, 69801 / 5000000, 23267 / 1250000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 30827 / 100,
        cert := { m := 616, r := 27 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 600, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 600, r := 0, t := 1 }),
        ((3, 7), .pdd (300) { m := 618, r := 9 / 10, t := 4 } 310 16 337 10000),
        ((3, 8), .pdd (183) { m := 618, r := 0, t := 1 } 310 0 0 1),
        ((3, 9), .dmax { m := 600, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 600, r := 0, t := 1 }),
        ((4, 6), .pdd (1220) { m := 618, r := 0, t := 1 } 310 0 0 1),
        ((4, 7), .pdd (610) { m := 618, r := 0, t := 1 } 310 0 0 1),
        ((4, 8), .dmax { m := 600, r := 0, t := 1 }),
        ((4, 9), .dmax { m := 600, r := 0, t := 1 }),
        ((5, 5), .pdd (6800) { m := 618, r := 0, t := 1 } 310 0 0 1),
        ((5, 6), .pdd (2370) { m := 618, r := 0, t := 1 } 310 0 0 1),
        ((5, 7), .pdd (1180) { m := 618, r := 0, t := 1 } 310 0 0 1),
        ((5, 8), .dmax { m := 600, r := 0, t := 1 }),
        ((7, 4), .pdd (119000) { m := 618, r := 0, t := 1 } 310 0 0 1),
        ((7, 5), .pdd (20200) { m := 618, r := 0, t := 1 } 310 0 0 1),
        ((7, 6), .pdd (7040) { m := 618, r := 0, t := 1 } 310 0 0 1)
      ]
    },
    {
      lamPrev := 316730000000000000000000,
      nextRow := {
        Rs := [1 / 100, 41 / 2000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [3999 / 10000000, 1601 / 1250000, 6617 / 2000000, 22057 / 5000000, 58819 / 10000000, 39213 / 5000000, 104569 / 10000000, 69713 / 5000000, 92951 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 30693 / 100,
        cert := { m := 613, r := 43 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 600, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 600, r := 0, t := 1 }),
        ((2, 9), .pdd (312 / 5) { m := 616, r := 1 / 2, t := 2 } 309 8 9 100),
        ((2, 10), .dmax { m := 600, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 1 }),
        ((3, 7), .pdd (259) { m := 616, r := 0, t := 1 } 309 1 7 10),
        ((3, 8), .pdd (161) { m := 616, r := 0, t := 1 } 309 0 0 1),
        ((3, 9), .dmax { m := 600, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 600, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 257790000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 11 / 500, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [33 / 62500, 703 / 500000, 1647 / 500000, 4393 / 1000000, 2929 / 500000, 7811 / 1000000, 2083 / 200000, 13887 / 1000000, 4629 / 250000, 30711 / 500000, 14681 / 100000, 460271 / 1000000],
        B' := 3047 / 10,
        cert := { m := 609, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 600, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 600, r := 0, t := 1 }),
        ((2, 9), .pdd (266 / 5) { m := 613, r := 4 / 5, t := 2 } 307 0 0 1),
        ((2, 10), .dmax { m := 600, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 183040000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 51 / 2000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 143 / 1000, 23 / 125, 11 / 42, 3 / 7],
        ds := [91 / 125000, 1871 / 1000000, 813 / 200000, 271 / 50000, 7227 / 1000000, 9637 / 1000000, 257 / 20000, 8567 / 500000, 11423 / 500000, 26811 / 500000, 69469 / 500000, 460271 / 1000000],
        B' := 7311 / 25,
        cert := { m := 584, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 600, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 600, r := 0, t := 1 }),
        ((2, 9), .pdd (40) { m := 609, r := 2 / 5, t := 2 } 305 1 3 10),
        ((2, 10), .dmax { m := 600, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 1 }),
        ((9, 3), .pdd (2490000) { m := 609, r := 2 / 5, t := 2 } 305 8 375 10000),
        ((9, 4), .pdd (115000) { m := 609, r := 0, t := 1 } 305 0 0 1),
        ((10, 3), .pdd (2500000) { m := 609, r := 2 / 5, t := 2 } 305 4 75 1000)
      ]
    }
  ]
}

theorem chain_13_G_m0_r0_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid0_thirteen_W_G none caps_13_w13_2 chain_13_G_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_thirteen_W_G_m0
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (_hgenum : GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13)
    (hprime_divs : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_thirteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 13 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_thirteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_thirteen_W_G primes_thirteen_W_G
    276 0 0 1 modulus_thirteen_W_G primes_thirteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_thirteen_W_G.toFinset, q) = NQ_thirteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_thirteen_W_G_eq.symm)
  have hdvd : 360360 * NQ_thirteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_13_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 13) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_thirteen_W_G) (Q := primes_thirteen_W_G.toFinset) (facs := facsBase13)
    (tab := GcdShiftGen.dmaxTable 13) (Mn := StagedCellsLow.sharpM_13)
    (B_mid := B_mid0_thirteen_W_G) (H0 := 802) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_13_ok hdvd GcdShiftGen.checkDmaxTable_13_ok sharpM_13_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_13_w13_2 chain_13_G_m0_r0
    rfl (by norm_num [chain_13_G_m0_r0]) rfl (by norm_num [chain_13_G_m0_r0])
    (fun k₀ hmax => h0_shape_thirteen_802 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_13_G_m0_r0, caps_13_w13_2] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w13_2_ok j hj1 hjle R hR0
        (by simpa [caps_13_w13_2] using hRle) (by simpa [caps_13_w13_2] using hcap_ne) s hs)
    chain_13_G_m0_r0_ok

def B_mid1_thirteen_W_G : ℚ := 290

def chain_13_G_m1_r0 : WIntervalChainRat := {
  r := 0,
  X := 338 / 401,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
    B' := 33981 / 100,
    cert := { m := 679, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 40555000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 80, 47 / 2000, 3 / 80, 101 / 2000, 67 / 1000, 167 / 2000, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 5041 / 10000000, 7919 / 5000000, 8539 / 2500000, 9151 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 8248 / 25,
        cert := { m := 659, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .dmax { m := 580, r := 0, t := 1 }),
        ((3, 9), .pdd (111 / 5) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((3, 10), .dmax { m := 580, r := 0, t := 1 }),
        ((4, 8), .pdd (471 / 10) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((4, 9), .dmax { m := 580, r := 0, t := 1 }),
        ((5, 7), .pdd (105) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((5, 8), .pdd (951 / 10) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((6, 6), .pdd (215) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((6, 7), .pdd (183) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((7, 5), .pdd (491) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((7, 6), .pdd (371) { m := 600, r := 0, t := 1 } 300 0 0 1)
      ]
    },
    {
      lamPrev := 8862900000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 47 / 1000, 129 / 2000, 9 / 125, 181 / 2000, 193 / 2000, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 283 / 80000, 47167 / 10000000, 6289 / 1000000, 41927 / 5000000, 55903 / 5000000, 57741 / 2000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 16297 / 50,
        cert := { m := 651, r := 22 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .dmax { m := 580, r := 0, t := 1 }),
        ((3, 9), .pdd (136 / 5) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((3, 10), .dmax { m := 580, r := 0, t := 1 }),
        ((4, 7), .pdd (62) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((4, 8), .pdd (529 / 10) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((4, 9), .dmax { m := 580, r := 0, t := 1 }),
        ((5, 6), .pdd (142) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((5, 7), .pdd (112) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((5, 8), .pdd (191 / 2) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((6, 5), .pdd (489) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((6, 6), .pdd (329) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((6, 7), .pdd (259) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((7, 5), .pdd (806) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((7, 6), .pdd (542) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((8, 4), .pdd (3850) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((8, 5), .pdd (1840) { m := 600, r := 0, t := 1 } 300 0 0 1)
      ]
    },
    {
      lamPrev := 4802200000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 29 / 1000, 101 / 2000, 67 / 1000, 41 / 500, 181 / 2000, 219 / 2000, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 6081 / 10000000, 26347 / 10000000, 5661 / 1250000, 1887 / 312500, 80513 / 10000000, 107351 / 10000000, 28627 / 2000000, 190847 / 10000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 32001 / 100,
        cert := { m := 640, r := 1 / 50, t := 2 }
      },
      closures := [
        ((3, 8), .pdd (174 / 5) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((3, 9), .pdd (153 / 5) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((3, 10), .dmax { m := 580, r := 0, t := 1 }),
        ((4, 7), .pdd (342 / 5) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((4, 8), .pdd (57) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((4, 9), .dmax { m := 580, r := 0, t := 1 }),
        ((5, 6), .pdd (168) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((5, 7), .pdd (128) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((5, 8), .pdd (106) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((6, 5), .pdd (492) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((6, 6), .pdd (316) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((6, 7), .pdd (240) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((8, 4), .pdd (3825) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((8, 5), .pdd (1710) { m := 600, r := 0, t := 1 } 300 0 0 1)
      ]
    },
    {
      lamPrev := 1929700000000000000000000,
      nextRow := {
        Rs := [1 / 182, 31 / 2000, 3 / 80, 101 / 2000, 67 / 1000, 351 / 4000, 23 / 250, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 8401 / 10000000, 6691 / 2000000, 44607 / 10000000, 59477 / 10000000, 79303 / 10000000, 52869 / 5000000, 17623 / 1250000, 187979 / 10000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 6339 / 20,
        cert := { m := 633, r := 9 / 10, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (79 / 5) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((2, 11), .dmax { m := 580, r := 0, t := 1 }),
        ((3, 8), .pdd (172 / 5) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((3, 9), .pdd (147 / 5) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((3, 10), .dmax { m := 580, r := 0, t := 1 }),
        ((6, 5), .pdd (646) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((6, 6), .pdd (387) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((6, 7), .pdd (280) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((7, 4), .pdd (3850) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((7, 5), .pdd (1550) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((7, 6), .pdd (928) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((8, 4), .pdd (4340) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((8, 5), .pdd (1740) { m := 600, r := 0, t := 1 } 300 0 0 1)
      ]
    },
    {
      lamPrev := 1204700000000000000000000,
      nextRow := {
        Rs := [1 / 182, 9 / 500, 3 / 80, 53 / 1000, 67 / 1000, 351 / 4000, 41 / 400, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 11751 / 10000000, 33283 / 10000000, 22189 / 5000000, 59171 / 10000000, 15779 / 2000000, 52597 / 5000000, 140259 / 10000000, 187013 / 10000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 31501 / 100,
        cert := { m := 630, r := 1 / 50, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (159 / 10) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((2, 11), .dmax { m := 580, r := 0, t := 1 }),
        ((4, 6), .pdd (142) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((4, 7), .pdd (100) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((4, 8), .pdd (789 / 10) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((4, 9), .dmax { m := 580, r := 0, t := 1 }),
        ((7, 4), .pdd (3870) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((7, 5), .pdd (1470) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((7, 6), .pdd (851) { m := 600, r := 0, t := 1 } 300 0 0 1)
      ]
    },
    {
      lamPrev := 892850000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1209 / 10000000, 3697 / 2500000, 16563 / 5000000, 44169 / 10000000, 58893 / 10000000, 3141 / 400000, 104701 / 10000000, 69801 / 5000000, 23267 / 1250000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 31371 / 100,
        cert := { m := 627, r := 21 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 580, r := 0, t := 1 }),
        ((2, 10), .pdd (79 / 5) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((2, 11), .dmax { m := 580, r := 0, t := 1 }),
        ((4, 6), .pdd (149) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((4, 7), .pdd (104) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((4, 8), .pdd (161 / 2) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((4, 9), .dmax { m := 580, r := 0, t := 1 }),
        ((5, 5), .pdd (512) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((5, 6), .pdd (289) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((5, 7), .pdd (201) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((5, 8), .dmax { m := 580, r := 0, t := 1 }),
        ((7, 4), .pdd (4130) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((7, 5), .pdd (1520) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((7, 6), .pdd (858) { m := 600, r := 0, t := 1 } 300 0 0 1)
      ]
    },
    {
      lamPrev := 732040000000000000000000,
      nextRow := {
        Rs := [3 / 500, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1439 / 10000000, 7279 / 5000000, 16563 / 5000000, 44169 / 10000000, 58893 / 10000000, 3141 / 400000, 104701 / 10000000, 69801 / 5000000, 23267 / 1250000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 7817 / 25,
        cert := { m := 625, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 580, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 624760000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1689 / 10000000, 3577 / 2500000, 16563 / 5000000, 44169 / 10000000, 58893 / 10000000, 3141 / 400000, 104701 / 10000000, 69801 / 5000000, 23267 / 1250000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 7794 / 25,
        cert := { m := 623, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 580, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 541580000000000000000000,
      nextRow := {
        Rs := [3 / 400, 1 / 50, 39 / 1000, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [2249 / 10000000, 3437 / 2500000, 16563 / 5000000, 44169 / 10000000, 58893 / 10000000, 3141 / 400000, 104701 / 10000000, 69801 / 5000000, 23267 / 1250000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 6203 / 20,
        cert := { m := 620, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 580, r := 0, t := 1 }),
        ((3, 7), .pdd (623 / 10) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((3, 8), .pdd (237 / 5) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((3, 9), .pdd (389 / 10) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((3, 10), .dmax { m := 580, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 423300000000000000000000,
      nextRow := {
        Rs := [1 / 125, 1 / 50, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [2559 / 10000000, 6719 / 5000000, 16563 / 5000000, 44169 / 10000000, 58893 / 10000000, 3141 / 400000, 104701 / 10000000, 69801 / 5000000, 23267 / 1250000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 15473 / 50,
        cert := { m := 618, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 580, r := 0, t := 1 }),
        ((3, 7), .pdd (318 / 5) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((3, 8), .pdd (48) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((3, 9), .pdd (39) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((3, 10), .dmax { m := 580, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 380600000000000000000000,
      nextRow := {
        Rs := [1 / 125, 41 / 2000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 131 / 1000, 5 / 28, 11 / 42, 3 / 7],
        ds := [2559 / 10000000, 1781 / 1250000, 1719 / 500000, 573 / 125000, 61121 / 10000000, 16299 / 2000000, 108661 / 10000000, 72441 / 5000000, 24147 / 1250000, 589011 / 10000000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 30767 / 100,
        cert := { m := 615, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (221 / 10) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((2, 10), .dmax { m := 580, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 580, r := 0, t := 1 }),
        ((9, 3), .pdd (237000) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((9, 4), .pdd (24000) { m := 600, r := 0, t := 1 } 300 0 0 1)
      ]
    },
    {
      lamPrev := 288650000000000000000000,
      nextRow := {
        Rs := [1 / 125, 9 / 400, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 7 / 50, 361 / 2000, 11 / 42, 3 / 7],
        ds := [2559 / 10000000, 2211 / 1250000, 39213 / 10000000, 13071 / 2500000, 4357 / 625000, 1859 / 200000, 61967 / 5000000, 82623 / 5000000, 27541 / 1250000, 259579 / 5000000, 144041 / 1000000, 2301357 / 5000000],
        B' := 15061 / 50,
        cert := { m := 602, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (111 / 5) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((2, 10), .dmax { m := 580, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 580, r := 0, t := 1 }),
        ((9, 3), .pdd (237000) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((9, 4), .pdd (22800) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((10, 3), .pdd (238000) { m := 600, r := 0, t := 1 } 300 0 0 1)
      ]
    },
    {
      lamPrev := 107080000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000, 37 / 200, 11 / 42, 3 / 7],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000, 53207 / 2500000, 299193 / 10000000, 15957 / 400000, 687313 / 5000000, 2301357 / 5000000],
        B' := 29371 / 100,
        cert := { m := 587, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (123 / 5) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((2, 10), .dmax { m := 580, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 580, r := 0, t := 1 }),
        ((8, 3), .pdd (261000) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((8, 4), .pdd (20800) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((8, 5), .pdd (6010) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((9, 3), .pdd (352000) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((9, 4), .pdd (28100) { m := 600, r := 0, t := 1 } 300 0 0 1),
        ((10, 3), .pdd (463000) { m := 600, r := 0, t := 1 } 300 0 0 1)
      ]
    },
    {
      lamPrev := 33733000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000, 37 / 200, 11 / 42, 3 / 7],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000, 29919 / 1000000, 9973 / 250000, 68731 / 500000, 460271 / 1000000],
        B' := 2881 / 10,
        cert := { m := 576, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 580, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 580, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_m1_r0_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid1_thirteen_W_G (some B_mid0_thirteen_W_G) caps_13_w13_2 chain_13_G_m1_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_thirteen_W_G_m1
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13)
    (hprime_divs : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_thirteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 13 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_thirteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_thirteen_W_G primes_thirteen_W_G
    276 0 0 1 modulus_thirteen_W_G primes_thirteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_thirteen_W_G.toFinset, q) = NQ_thirteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_thirteen_W_G_eq.symm)
  have hdvd : 360360 * NQ_thirteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_13_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 13) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_thirteen_W_G) (Q := primes_thirteen_W_G.toFinset) (facs := facsBase13)
    (tab := GcdShiftGen.dmaxTable 13) (Mn := StagedCellsLow.sharpM_13)
    (B_mid := B_mid1_thirteen_W_G) (H0 := 802) (B_prior := (some B_mid0_thirteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_13_ok hdvd GcdShiftGen.checkDmaxTable_13_ok sharpM_13_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_thirteen_W_G_m0 hprev hgenum hprime_divs v hv hprim) (by norm_num)
    caps_13_w13_2 chain_13_G_m1_r0
    rfl (by norm_num [chain_13_G_m1_r0]) rfl (by norm_num [chain_13_G_m1_r0])
    (fun k₀ hmax => h0_shape_thirteen_802 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_13_G_m1_r0, caps_13_w13_2] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w13_2_ok j hj1 hjle R hR0
        (by simpa [caps_13_w13_2] using hRle) (by simpa [caps_13_w13_2] using hcap_ne) s hs)
    chain_13_G_m1_r0_ok

def B_mid2_thirteen_W_G : ℚ := 288

def chain_13_G_m2_r0 : WIntervalChainRat := {
  r := 0,
  X := 338 / 401,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
    B' := 33981 / 100,
    cert := { m := 679, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 40555000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 49 / 2000, 3 / 80, 101 / 2000, 67 / 1000, 9 / 100, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 223 / 500000, 18339 / 10000000, 8059 / 2500000, 9151 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 16507 / 50,
        cert := { m := 660, r := 7 / 25, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (32 / 5) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((3, 10), .dmax { m := 576, r := 0, t := 1 }),
        ((4, 8), .pdd (12) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((4, 9), .pdd (133 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((5, 7), .pdd (43 / 2) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((5, 8), .pdd (243 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((6, 6), .pdd (327 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((6, 7), .pdd (377 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((7, 5), .pdd (40) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((7, 6), .pdd (469 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1)
      ]
    },
    {
      lamPrev := 9166600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 99 / 2000, 67 / 1000, 31 / 400, 181 / 2000, 213 / 2000, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 10949 / 2500000, 11679 / 2000000, 3893 / 500000, 51907 / 5000000, 138419 / 10000000, 207513 / 10000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 6423 / 20,
        cert := { m := 642, r := 3 / 10, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 576, r := 0, t := 1 }),
        ((3, 9), .pdd (811 / 100) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((3, 10), .dmax { m := 576, r := 0, t := 1 }),
        ((4, 7), .pdd (117 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((4, 8), .pdd (62 / 5) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((4, 9), .pdd (131 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((5, 6), .pdd (20) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((5, 7), .pdd (213 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((5, 8), .pdd (113 / 5) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((6, 5), .pdd (202 / 5) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((6, 6), .pdd (423 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((6, 7), .pdd (45) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((7, 5), .pdd (388 / 5) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((7, 6), .pdd (407 / 5) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((8, 4), .pdd (137) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((8, 5), .pdd (134) { m := 580, r := 0, t := 1 } 290 0 0 1)
      ]
    },
    {
      lamPrev := 2297100000000000000000000,
      nextRow := {
        Rs := [1 / 182, 31 / 2000, 3 / 80, 101 / 2000, 67 / 1000, 351 / 4000, 199 / 2000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 8401 / 10000000, 6691 / 2000000, 44607 / 10000000, 59477 / 10000000, 79303 / 10000000, 52869 / 5000000, 17623 / 1250000, 187979 / 10000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 6339 / 20,
        cert := { m := 633, r := 9 / 10, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (521 / 100) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((2, 11), .dmax { m := 576, r := 0, t := 1 }),
        ((3, 8), .pdd (209 / 25) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((3, 9), .pdd (423 / 50) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((3, 10), .dmax { m := 576, r := 0, t := 1 }),
        ((4, 7), .pdd (179 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((4, 8), .pdd (179 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((4, 9), .dmax { m := 576, r := 0, t := 1 }),
        ((6, 5), .pdd (292 / 5) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((6, 6), .pdd (551 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((6, 7), .pdd (543 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((7, 4), .pdd (138) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((7, 5), .pdd (115) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((7, 6), .pdd (109) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((8, 4), .pdd (188) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((8, 5), .pdd (157) { m := 580, r := 0, t := 1 } 290 0 0 1)
      ]
    },
    {
      lamPrev := 1204700000000000000000000,
      nextRow := {
        Rs := [1 / 182, 19 / 1000, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 13231 / 10000000, 33207 / 10000000, 44277 / 10000000, 14759 / 2500000, 15743 / 2000000, 52477 / 5000000, 139939 / 10000000, 93293 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 15717 / 50,
        cert := { m := 628, r := 17 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (523 / 100) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((2, 11), .dmax { m := 576, r := 0, t := 1 }),
        ((4, 6), .pdd (203 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((4, 7), .pdd (193 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((4, 8), .pdd (189 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((4, 9), .dmax { m := 576, r := 0, t := 1 }),
        ((5, 5), .pdd (437 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((5, 6), .pdd (196 / 5) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((5, 7), .pdd (187 / 5) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((5, 8), .pdd (73 / 2) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((7, 4), .pdd (166) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((7, 5), .pdd (130) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((7, 6), .pdd (117) { m := 580, r := 0, t := 1 } 290 0 0 1)
      ]
    },
    {
      lamPrev := 805760000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 263 / 2000, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 1479 / 1000000, 34691 / 10000000, 9251 / 2000000, 30837 / 5000000, 82233 / 10000000, 27411 / 2500000, 146193 / 10000000, 48731 / 2500000, 583761 / 10000000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 7799 / 25,
        cert := { m := 623, r := 23 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (553 / 100) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((2, 11), .dmax { m := 576, r := 0, t := 1 }),
        ((9, 3), .pdd (1600) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((9, 4), .pdd (739) { m := 580, r := 0, t := 1 } 290 0 0 1)
      ]
    },
    {
      lamPrev := 558500000000000000000000,
      nextRow := {
        Rs := [3 / 500, 1 / 50, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 287 / 2000, 37 / 200, 11 / 42, 3 / 7],
        ds := [1439 / 10000000, 7279 / 5000000, 41469 / 10000000, 13823 / 2500000, 73723 / 10000000, 49149 / 5000000, 16383 / 1250000, 174753 / 10000000, 58251 / 2500000, 109051 / 2000000, 687313 / 5000000, 2301357 / 5000000],
        B' := 30367 / 100,
        cert := { m := 607, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 576, r := 0, t := 1 }),
        ((3, 7), .pdd (119 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((3, 8), .pdd (113 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((3, 9), .pdd (109 / 10) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((3, 10), .dmax { m := 576, r := 0, t := 1 }),
        ((9, 3), .pdd (1600) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((9, 4), .pdd (692) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((10, 3), .pdd (1600) { m := 580, r := 0, t := 1 } 290 0 0 1)
      ]
    },
    {
      lamPrev := 156040000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000, 37 / 200, 11 / 42, 3 / 7],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000, 53207 / 2500000, 299193 / 10000000, 15957 / 400000, 687313 / 5000000, 2301357 / 5000000],
        B' := 29371 / 100,
        cert := { m := 587, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 576, r := 0, t := 1 }),
        ((2, 9), .pdd (673 / 100) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((2, 10), .dmax { m := 576, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 576, r := 0, t := 1 }),
        ((8, 3), .pdd (2370) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((8, 4), .pdd (802) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((8, 5), .pdd (496) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((9, 3), .pdd (3190) { m := 580, r := 0, t := 1 } 290 0 0 1),
        ((9, 4), .pdd (1080) { m := 580, r := 0, t := 1 } 290 0 0 1)
      ]
    },
    {
      lamPrev := 33733000000000000000000,
      nextRow := {
        Rs := [1 / 80, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000, 37 / 200, 11 / 42, 3 / 7],
        ds := [39 / 62500, 491 / 200000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000, 29919 / 1000000, 9973 / 250000, 68731 / 500000, 460271 / 1000000],
        B' := 14441 / 50,
        cert := { m := 577, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 576, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 576, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 15896000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000, 153 / 800, 11 / 42, 3 / 7],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000, 15599 / 500000, 48019 / 1000000, 128057 / 1000000, 460271 / 1000000],
        B' := 7177 / 25,
        cert := { m := 574, r := 4 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 576, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 576, r := 0, t := 1 }),
        ((10, 2), .pdd (536000) { m := 577, r := 0, t := 1 } 289 0 0 1),
        ((10, 3), .pdd (12500) { m := 577, r := 0, t := 1 } 289 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_m2_r0_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid2_thirteen_W_G (some B_mid1_thirteen_W_G) caps_13_w13_2 chain_13_G_m2_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_thirteen_W_G_m2
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13)
    (hprime_divs : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_thirteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 13 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_thirteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_thirteen_W_G primes_thirteen_W_G
    276 0 0 1 modulus_thirteen_W_G primes_thirteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_thirteen_W_G.toFinset, q) = NQ_thirteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_thirteen_W_G_eq.symm)
  have hdvd : 360360 * NQ_thirteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_13_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 13) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_thirteen_W_G) (Q := primes_thirteen_W_G.toFinset) (facs := facsBase13)
    (tab := GcdShiftGen.dmaxTable 13) (Mn := StagedCellsLow.sharpM_13)
    (B_mid := B_mid2_thirteen_W_G) (H0 := 802) (B_prior := (some B_mid1_thirteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_13_ok hdvd GcdShiftGen.checkDmaxTable_13_ok sharpM_13_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_thirteen_W_G_m1 hprev hgenum hprime_divs v hv hprim) (by norm_num)
    caps_13_w13_2 chain_13_G_m2_r0
    rfl (by norm_num [chain_13_G_m2_r0]) rfl (by norm_num [chain_13_G_m2_r0])
    (fun k₀ hmax => h0_shape_thirteen_802 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_13_G_m2_r0, caps_13_w13_2] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w13_2_ok j hj1 hjle R hR0
        (by simpa [caps_13_w13_2] using hRle) (by simpa [caps_13_w13_2] using hcap_ne) s hs)
    chain_13_G_m2_r0_ok

def B_mid3_thirteen_W_G : ℚ := 286

def chain_13_G_m3_i0_r3 : WIntervalChainRat := {
  r := 3,
  X := 67600 / 433,
  Dcell := 63,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 3381 / 10,
    cert := { m := 676, r := 1 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 10605000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 9 / 400, 3 / 80, 101 / 2000, 67 / 1000, 169 / 2000, 2 / 21, 9 / 70],
        ds := [1207 / 10000000, 223 / 500000, 14579 / 10000000, 8759 / 2500000, 9343 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000, 149191 / 5000000],
        B' := 1317 / 4,
        cert := { m := 658, r := 1 / 2, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (497 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((4, 8), .pdd (407 / 50) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 9), .pdd (236 / 25) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 7), .pdd (137 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 8), .pdd (82 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 6), .pdd (96 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 7), .pdd (24) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 5), .pdd (243 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 6), .pdd (161 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    },
    {
      lamPrev := 2717100000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 11 / 250, 31 / 500, 141 / 2000, 181 / 2000, 39 / 400, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 1809 / 500000, 603 / 125000, 201 / 31250, 85761 / 10000000, 114349 / 10000000, 140473 / 5000000],
        B' := 8092 / 25,
        cert := { m := 647, r := 9 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((3, 9), .pdd (557 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((4, 7), .pdd (423 / 50) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 8), .pdd (959 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 9), .pdd (107 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 6), .pdd (64 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 7), .pdd (149 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 8), .pdd (169 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 5), .pdd (243 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 6), .pdd (289 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 7), .pdd (168 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 5), .pdd (191 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 6), .pdd (228 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((8, 4), .pdd (703 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((8, 5), .pdd (847 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    },
    {
      lamPrev := 1153200000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 57 / 2000, 101 / 2000, 67 / 1000, 169 / 2000, 181 / 2000, 29 / 250, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 25197 / 10000000, 45371 / 10000000, 12099 / 2000000, 4033 / 500000, 107547 / 10000000, 143397 / 10000000, 47799 / 2500000],
        B' := 7963 / 25,
        cert := { m := 637, r := 1 / 25, t := 2 }
      },
      closures := [
        ((3, 8), .pdd (157 / 25) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 9), .pdd (679 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((4, 7), .pdd (921 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 8), .pdd (101 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 9), .pdd (109 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 6), .pdd (31 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 7), .pdd (86 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 8), .pdd (94 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 5), .pdd (49 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 6), .pdd (137 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 7), .pdd (152 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((8, 4), .pdd (352 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((8, 5), .pdd (769 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    },
    {
      lamPrev := 521840000000000000000000,
      nextRow := {
        Rs := [1 / 182, 31 / 2000, 71 / 2000, 101 / 2000, 67 / 1000, 351 / 4000, 12 / 125, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 8401 / 10000000, 6691 / 2000000, 44607 / 10000000, 59477 / 10000000, 79303 / 10000000, 52869 / 5000000, 17623 / 1250000, 187979 / 10000000],
        B' := 7881 / 25,
        cert := { m := 630, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (419 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((2, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((3, 8), .pdd (25 / 4) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 9), .pdd (659 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((6, 5), .pdd (65 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 6), .pdd (171 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 7), .pdd (363 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 4), .pdd (351 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 5), .pdd (701 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 6), .pdd (369 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((8, 4), .pdd (877 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((8, 5), .pdd (438 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    },
    {
      lamPrev := 314990000000000000000000,
      nextRow := {
        Rs := [1 / 182, 37 / 2000, 3 / 80, 21 / 400, 17 / 250, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 12481 / 10000000, 16623 / 5000000, 5541 / 1250000, 1847 / 312500, 39403 / 5000000, 4203 / 400000, 140101 / 10000000, 93401 / 5000000],
        B' := 7824 / 25,
        cert := { m := 625, r := 23 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (83 / 20) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((2, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((3, 8), .pdd (681 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 9), .pdd (707 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((4, 6), .pdd (129 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 7), .pdd (133 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 8), .pdd (69 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 9), .dmax { m := 572, r := 0, t := 1 }),
        ((5, 5), .pdd (122 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 6), .pdd (247 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 7), .pdd (128 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 8), .pdd (53 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 4), .pdd (717 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 5), .pdd (338 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 6), .pdd (137 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    },
    {
      lamPrev := 221550000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70],
        ds := [1209 / 10000000, 3697 / 2500000, 16563 / 5000000, 44169 / 10000000, 58893 / 10000000, 3141 / 400000, 104701 / 10000000, 69801 / 5000000, 23267 / 1250000],
        B' := 31201 / 100,
        cert := { m := 624, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 12), .dmax { m := 572, r := 0, t := 1 }),
        ((2, 10), .pdd (213 / 50) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((2, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((4, 6), .pdd (68 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 7), .pdd (69 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 8), .pdd (141 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 9), .dmax { m := 572, r := 0, t := 1 }),
        ((5, 5), .pdd (267 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 6), .pdd (132 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 7), .pdd (267 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 8), .pdd (137 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    },
    {
      lamPrev := 191420000000000000000000,
      nextRow := {
        Rs := [3 / 500, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70],
        ds := [1439 / 10000000, 7279 / 5000000, 16563 / 5000000, 44169 / 10000000, 58893 / 10000000, 3141 / 400000, 104701 / 10000000, 69801 / 5000000, 23267 / 1250000],
        B' := 15549 / 50,
        cert := { m := 621, r := 24 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 572, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 163370000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 263 / 2000],
        ds := [1689 / 10000000, 3577 / 2500000, 34691 / 10000000, 9251 / 2000000, 30837 / 5000000, 82233 / 10000000, 27411 / 2500000, 146193 / 10000000, 48731 / 2500000],
        B' := 6159 / 20,
        cert := { m := 615, r := 9 / 10, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 572, r := 0, t := 1 }),
        ((9, 3), .pdd (588) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((9, 4), .pdd (369) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    },
    {
      lamPrev := 102530000000000000000000,
      nextRow := {
        Rs := [1 / 125, 1 / 50, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 147 / 1000],
        ds := [2559 / 10000000, 6719 / 5000000, 43557 / 10000000, 58077 / 10000000, 19359 / 2500000, 6453 / 625000, 2151 / 156250, 1434 / 78125, 244737 / 10000000],
        B' := 2953 / 10,
        cert := { m := 590, r := 3 / 5, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 572, r := 0, t := 1 }),
        ((3, 7), .pdd (427 / 50) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 8), .pdd (212 / 25) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 9), .pdd (849 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((9, 3), .pdd (590) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((9, 4), .pdd (338) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    },
    {
      lamPrev := 14648000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000],
        ds := [2889 / 10000000, 27909 / 10000000, 4657 / 1250000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000, 53207 / 2500000, 311981 / 10000000],
        B' := 14389 / 50,
        cert := { m := 575, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 572, r := 0, t := 1 }),
        ((2, 9), .pdd (619 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((2, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((8, 3), .pdd (1560) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((8, 4), .pdd (620) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((8, 5), .pdd (412) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((9, 3), .pdd (2110) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((9, 4), .pdd (836) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    },
    {
      lamPrev := 4603600000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000, 15599 / 500000],
        B' := 28289 / 100,
        cert := { m := 565, r := 39 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 572, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_m3_i0_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid3_thirteen_W_G (some B_mid2_thirteen_W_G) caps_13_w13_2 chain_13_G_m3_i0_r3 = true := by
  decide +kernel

def chain_13_G_m3_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 71182800 / 20417,
  Dcell := 1053,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 16773 / 50,
    cert := { m := 670, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 13 / 500, 3 / 80, 101 / 2000, 67 / 1000, 87 / 1000, 2 / 21],
        ds := [1207 / 10000000, 6081 / 10000000, 4937 / 2500000, 29207 / 10000000, 9151 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000],
        B' := 16197 / 50,
        cert := { m := 647, r := 22 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((3, 9), .pdd (124 / 25) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((4, 8), .pdd (89 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 9), .pdd (11) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 7), .pdd (29 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 8), .pdd (18) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 6), .pdd (41 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 7), .pdd (127 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 5), .pdd (49 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 6), .pdd (319 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    },
    {
      lamPrev := 898620000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 101 / 2000, 67 / 1000, 159 / 2000, 181 / 2000, 219 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 22851 / 5000000, 7617 / 1250000, 81249 / 10000000, 27083 / 2500000, 9499 / 625000],
        B' := 7818 / 25,
        cert := { m := 625, r := 11 / 25, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (359 / 50) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((4, 7), .pdd (421 / 50) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 8), .pdd (971 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 9), .pdd (113 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 6), .pdd (14) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 7), .pdd (157 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 8), .pdd (181 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 5), .pdd (49 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 6), .pdd (28) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 7), .pdd (63 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 5), .pdd (497 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 6), .pdd (284 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((8, 4), .pdd (353 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((8, 5), .pdd (797 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    },
    {
      lamPrev := 160010000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 1 / 50, 3 / 80, 109 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500],
        ds := [1689 / 10000000, 3577 / 2500000, 8049 / 2000000, 60021 / 10000000, 20007 / 2500000, 21341 / 2000000, 71137 / 5000000, 189699 / 10000000],
        B' := 29311 / 100,
        cert := { m := 586, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 572, r := 0, t := 1 }),
        ((2, 10), .pdd (453 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((2, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((3, 8), .pdd (37 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 9), .pdd (817 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((4, 6), .pdd (129 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 7), .pdd (133 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 8), .pdd (143 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 9), .dmax { m := 572, r := 0, t := 1 }),
        ((5, 5), .pdd (122 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 6), .pdd (122 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 7), .pdd (25) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 8), .pdd (269 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 5), .pdd (437 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 6), .pdd (219 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 7), .pdd (449 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 4), .pdd (781 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 5), .pdd (362 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 6), .pdd (145 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((8, 4), .pdd (127) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((8, 5), .pdd (118) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    },
    {
      lamPrev := 7826900000000000000000,
      nextRow := {
        Rs := [3 / 250, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000],
        ds := [23 / 40000, 2503 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000],
        B' := 14083 / 50,
        cert := { m := 563, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 572, r := 0, t := 1 }),
        ((2, 9), .pdd (353 / 50) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((2, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((3, 7), .pdd (83 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 8), .pdd (79 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 9), .dmax { m := 572, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((4, 6), .pdd (198 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 7), .pdd (69 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 8), .pdd (164 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 9), .dmax { m := 572, r := 0, t := 1 }),
        ((8, 3), .pdd (1680) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((8, 4), .pdd (655) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((8, 5), .pdd (431) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_m3_i0_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid3_thirteen_W_G (some B_mid2_thirteen_W_G) caps_13_w13_2 chain_13_G_m3_i0_r4 = true := by
  decide +kernel

def chain_13_G_m3_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 3271 / 10,
    cert := { m := 654, r := 1 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 93 / 2000, 123 / 2000, 17 / 250, 181 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 37357 / 10000000, 4981 / 1000000, 33207 / 5000000, 28527 / 2000000],
        B' := 15311 / 50,
        cert := { m := 612, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((3, 9), .pdd (169 / 25) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((4, 7), .pdd (839 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 8), .pdd (51 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 9), .dmax { m := 572, r := 0, t := 1 }),
        ((5, 6), .pdd (64 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 7), .pdd (81 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 8), .pdd (197 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 5), .pdd (123 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 6), .pdd (307 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 7), .pdd (389 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 5), .pdd (359 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 6), .pdd (449 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    },
    {
      lamPrev := 43707000000000000000000,
      nextRow := {
        Rs := [1 / 125, 49 / 2000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000],
        ds := [2559 / 10000000, 21447 / 10000000, 4251 / 1000000, 1417 / 250000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000],
        B' := 28043 / 100,
        cert := { m := 560, r := 43 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 572, r := 0, t := 1 }),
        ((2, 9), .pdd (4923 / 1000) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((2, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((3, 7), .pdd (224 / 25) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 8), .pdd (477 / 50) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 9), .pdd (101 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((4, 6), .pdd (35 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 7), .pdd (93 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 8), .pdd (99 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 9), .dmax { m := 572, r := 0, t := 1 }),
        ((5, 5), .pdd (173 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 6), .pdd (339 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 7), .pdd (36) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 8), .dmax { m := 572, r := 0, t := 1 }),
        ((6, 5), .pdd (62) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 6), .pdd (304 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 7), .pdd (323 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 4), .pdd (121) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 5), .pdd (103) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((7, 6), .pdd (101) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_m3_i0_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid3_thirteen_W_G (some B_mid2_thirteen_W_G) caps_13_w13_2 chain_13_G_m3_i0_r5 = true := by
  decide +kernel

def chain_13_G_m3_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [3 / 400, 1 / 50, 3 / 80, 53 / 1000, 67 / 1000, 351 / 4000],
        ds := [2249 / 10000000, 3437 / 2500000, 1989 / 500000, 663 / 125000, 70721 / 10000000, 128429 / 10000000],
        B' := 27489 / 100,
        cert := { m := 549, r := 39 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 572, r := 0, t := 1 }),
        ((2, 10), .pdd (241 / 50) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((2, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((3, 8), .pdd (8) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 9), .pdd (219 / 25) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((4, 6), .pdd (129 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 7), .pdd (29 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 8), .pdd (16) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 9), .dmax { m := 572, r := 0, t := 1 }),
        ((5, 6), .pdd (129 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 7), .pdd (289 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 8), .pdd (32) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 5), .pdd (373 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 6), .pdd (421 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((6, 7), .pdd (471 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_m3_i0_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid3_thirteen_W_G (some B_mid2_thirteen_W_G) caps_13_w13_2 chain_13_G_m3_i0_r6 = true := by
  decide +kernel

def chain_13_G_m3_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 6001 / 20,
    cert := { m := 600, r := 1 / 10, t := 2 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [1 / 100, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000],
        ds := [3999 / 10000000, 26799 / 10000000, 4657 / 1250000, 55141 / 10000000, 19251 / 2500000],
        B' := 1291 / 5,
        cert := { m := 516, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 572, r := 0, t := 1 }),
        ((2, 9), .pdd (653 / 100) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((2, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((3, 7), .pdd (72 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 8), .pdd (29 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 9), .dmax { m := 572, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((4, 6), .pdd (61 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 7), .pdd (299 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 8), .pdd (30) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 9), .dmax { m := 572, r := 0, t := 1 }),
        ((5, 5), .pdd (631 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 6), .pdd (591 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 7), .pdd (58) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((5, 8), .dmax { m := 572, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_m3_i0_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid3_thirteen_W_G (some B_mid2_thirteen_W_G) caps_13_w13_2 chain_13_G_m3_i0_r7 = true := by
  decide +kernel

def chain_13_G_m3_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 100, 111 / 4000, 33 / 800, 111 / 2000],
        ds := [3999 / 10000000, 26799 / 10000000, 4657 / 1250000, 55141 / 10000000],
        B' := 26641 / 100,
        cert := { m := 532, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 572, r := 0, t := 1 }),
        ((2, 9), .pdd (161 / 25) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((2, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 572, r := 0, t := 1 }),
        ((3, 7), .pdd (71 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 8), .pdd (71 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((3, 9), .dmax { m := 572, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 572, r := 0, t := 1 }),
        ((4, 6), .pdd (299 / 10) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 7), .pdd (147 / 5) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 8), .pdd (59 / 2) { m := 576, r := 0, t := 1 } 288 0 0 1),
        ((4, 9), .dmax { m := 572, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_m3_i0_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid3_thirteen_W_G (some B_mid2_thirteen_W_G) caps_13_w13_2 chain_13_G_m3_i0_r8 = true := by
  decide +kernel

private def Wlo_13_G_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_13_G_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 13 / 2

private def capsOf_13_G_m3 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_13_w13_2

private def chainOf_13_G_m3 (iv : Fin 1) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_13_G_m3_i0_r3
  | _, 1 => chain_13_G_m3_i0_r4
  | _, 2 => chain_13_G_m3_i0_r5
  | _, 3 => chain_13_G_m3_i0_r6
  | _, 4 => chain_13_G_m3_i0_r7
  | _, _ => chain_13_G_m3_i0_r8

private def ivList_13_G_m3 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_thirteen_W_G_m3
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13)
    (hprime_divs : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_thirteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 13 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid3_thirteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_thirteen_W_G primes_thirteen_W_G
    276 0 0 1 modulus_thirteen_W_G primes_thirteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_thirteen_W_G.toFinset, q) = NQ_thirteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_thirteen_W_G_eq.symm)
  have hdvd : 360360 * NQ_thirteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_13_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 13) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_thirteen_W_G) (Q := primes_thirteen_W_G.toFinset) (facs := facsBase13)
    (tab := GcdShiftGen.dmaxTable 13) (Mn := StagedCellsLow.sharpM_13)
    (B_mid := B_mid3_thirteen_W_G) (B_prior := (some B_mid2_thirteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_13_ok hdvd GcdShiftGen.checkDmaxTable_13_ok sharpM_13_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_thirteen_W_G_m2 hprev hgenum hprime_divs v hv hprim)
    ivList_13_G_m3 Wlo_13_G_m3 Whi_13_G_m3 capsOf_13_G_m3 (fun _ => Fin 6) chainOf_13_G_m3
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_13_G_m3], by norm_num [Wlo_13_G_m3]; linarith, by norm_num [Whi_13_G_m3]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_13 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · have hrow : effCapG_13 3 a ≤ 63 := effCapG_13_rowCap_3 a hra ha_le
        have hr_eq : (chainOf_13_G_m3 iv ⟨0, by omega⟩).r = 3 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_13_G_m3 iv ⟨0, by omega⟩).Dcell = 63 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 3),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 3) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 3) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_13 4 a ≤ 1053 := effCapG_13_rowCap_4 a hra ha_le
        have hr_eq : (chainOf_13_G_m3 iv ⟨1, by omega⟩).r = 4 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_13_G_m3 iv ⟨1, by omega⟩).Dcell = 1053 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 4),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 4) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 4) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_13 5 a ≤ 13609 := effCapG_13_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_13_G_m3 iv ⟨2, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_13_G_m3 iv ⟨2, by omega⟩).Dcell = 13609 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_13 6 a ≤ 153954 := effCapG_13_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_13_G_m3 iv ⟨3, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_13_G_m3 iv ⟨3, by omega⟩).Dcell = 153954 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_13 7 a ≤ 2464727 := effCapG_13_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_13_G_m3 iv ⟨4, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_13_G_m3 iv ⟨4, by omega⟩).Dcell = 2464727 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_13 8 a ≤ 815730721 := effCapG_13_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_13_G_m3 iv ⟨5, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_13_G_m3 iv ⟨5, by omega⟩).Dcell = 815730721 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_13_G_m3 iv ⟨5, by omega⟩).r = 8 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_13_G_m3 iv ⟨5, by omega⟩).Dcell = 815730721 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 8),
          ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_13_G_m3 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_13_G_m3_i0_r3 from rfl]; dsimp only [chain_13_G_m3_i0_r3]
        exact MultiRankShapeCert.schurW (by omega) (27279 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r3 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G_m3 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_13_G_m3_i0_r4 from rfl]; dsimp only [chain_13_G_m3_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (20417 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G_m3 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_13_G_m3_i0_r5 from rfl]; dsimp only [chain_13_G_m3_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G_m3 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_13_G_m3_i0_r6 from rfl]; dsimp only [chain_13_G_m3_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G_m3 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_13_G_m3_i0_r7 from rfl]; dsimp only [chain_13_G_m3_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G_m3 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_13_G_m3_i0_r8 from rfl]; dsimp only [chain_13_G_m3_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w13_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_G_m3, caps_13_w13_2] using hRle) (by simpa [capsOf_13_G_m3, caps_13_w13_2] using hcap_ne) s hs
      simpa [Whi_13_G_m3] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_13_G_m3_i0_r3_ok
      · exact chain_13_G_m3_i0_r4_ok
      · exact chain_13_G_m3_i0_r5_ok
      · exact chain_13_G_m3_i0_r6_ok
      · exact chain_13_G_m3_i0_r7_ok
      · exact chain_13_G_m3_i0_r8_ok

def B_mid4_thirteen_W_G : ℚ := 283

def chain_13_G_m4_i0_r3 : WIntervalChainRat := {
  r := 3,
  X := 67600 / 433,
  Dcell := 63,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 3381 / 10,
    cert := { m := 676, r := 1 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 10605000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 9 / 400, 3 / 80, 101 / 2000, 67 / 1000, 171 / 2000, 2 / 21, 9 / 70],
        ds := [1207 / 10000000, 223 / 500000, 14579 / 10000000, 8759 / 2500000, 9343 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000, 149191 / 5000000],
        B' := 1317 / 4,
        cert := { m := 658, r := 1 / 2, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (391 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((4, 8), .pdd (31 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 9), .pdd (743 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 7), .pdd (999 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 8), .pdd (25 / 2) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 6), .pdd (66 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 7), .pdd (35 / 2) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 5), .pdd (149 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 6), .pdd (43 / 2) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    },
    {
      lamPrev := 2717100000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 89 / 2000, 1 / 16, 143 / 2000, 181 / 2000, 199 / 2000, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 18907 / 5000000, 50419 / 10000000, 33613 / 5000000, 17927 / 2000000, 59757 / 5000000, 265187 / 10000000],
        B' := 16131 / 50,
        cert := { m := 645, r := 6 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((3, 9), .pdd (219 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((4, 7), .pdd (607 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 8), .pdd (359 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 9), .pdd (33 / 4) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 6), .pdd (869 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 7), .pdd (107 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 8), .pdd (127 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 5), .pdd (74 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 6), .pdd (193 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 7), .pdd (119 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 5), .pdd (24) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 6), .pdd (313 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((8, 4), .pdd (181 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((8, 5), .pdd (503 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    },
    {
      lamPrev := 979500000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 61 / 2000, 101 / 2000, 67 / 1000, 351 / 4000, 181 / 2000, 49 / 400, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 29917 / 10000000, 44799 / 10000000, 59733 / 10000000, 19911 / 2500000, 6637 / 625000, 71481 / 5000000, 190617 / 10000000],
        B' := 15889 / 50,
        cert := { m := 635, r := 14 / 25, t := 4 }
      },
      closures := [
        ((3, 8), .pdd (233 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 9), .pdd (259 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((4, 7), .pdd (177 / 25) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 8), .pdd (201 / 25) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 9), .pdd (447 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 6), .pdd (113 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 7), .pdd (66 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 8), .pdd (15) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 5), .pdd (153 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 6), .pdd (37 / 2) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 7), .pdd (43 / 2) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((8, 4), .pdd (361 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((8, 5), .pdd (447 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    },
    {
      lamPrev := 465200000000000000000000,
      nextRow := {
        Rs := [1 / 182, 33 / 2000, 37 / 1000, 101 / 2000, 67 / 1000, 351 / 4000, 101 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 9681 / 10000000, 3339 / 1000000, 1113 / 250000, 371 / 62500, 79147 / 10000000, 10553 / 1000000, 140707 / 10000000, 18761 / 1000000],
        B' := 31441 / 100,
        cert := { m := 628, r := 41 / 50, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (83 / 25) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((2, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((3, 8), .pdd (47 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 9), .pdd (511 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((7, 4), .pdd (36) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 5), .pdd (41) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 6), .pdd (467 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((8, 4), .pdd (509 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((8, 5), .pdd (58) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    },
    {
      lamPrev := 277120000000000000000000,
      nextRow := {
        Rs := [1 / 182, 39 / 2000, 3 / 80, 11 / 200, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 14001 / 10000000, 33167 / 10000000, 44223 / 10000000, 11793 / 2000000, 78621 / 10000000, 104829 / 10000000, 139773 / 10000000, 46591 / 2500000],
        B' := 7808 / 25,
        cert := { m := 624, r := 16 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (83 / 25) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((2, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((3, 8), .pdd (537 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 9), .pdd (287 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((4, 6), .pdd (869 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 7), .pdd (947 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 8), .pdd (51 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 9), .dmax { m := 566, r := 0, t := 1 }),
        ((5, 5), .pdd (76 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 6), .pdd (83 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 7), .pdd (181 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 8), .pdd (39 / 2) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 4), .pdd (42) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 5), .pdd (45) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 6), .pdd (493 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    },
    {
      lamPrev := 200780000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 13 / 100],
        ds := [1207 / 10000000, 1479 / 1000000, 6777 / 2000000, 45181 / 10000000, 30121 / 5000000, 80323 / 10000000, 53549 / 5000000, 71399 / 5000000, 95199 / 5000000],
        B' := 15549 / 50,
        cert := { m := 621, r := 24 / 25, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (351 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((2, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((4, 6), .pdd (969 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 7), .pdd (52 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 8), .pdd (111 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 9), .dmax { m := 566, r := 0, t := 1 }),
        ((9, 3), .pdd (2157 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((9, 4), .pdd (185) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    },
    {
      lamPrev := 163610000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 273 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 37443 / 10000000, 1997 / 400000, 66567 / 10000000, 22189 / 2500000, 59171 / 5000000, 15779 / 1000000, 210387 / 10000000],
        B' := 7661 / 25,
        cert := { m := 612, r := 22 / 25, t := 6 }
      },
      closures := [
        ((9, 3), .pdd (216) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((9, 4), .pdd (178) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    },
    {
      lamPrev := 81336000000000000000000,
      nextRow := {
        Rs := [3 / 400, 21 / 1000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 627 / 4000],
        ds := [2249 / 10000000, 3847 / 2500000, 22203 / 5000000, 59209 / 10000000, 39473 / 5000000, 21151 / 2000000, 141007 / 10000000, 18801 / 1000000, 347747 / 10000000],
        B' := 29213 / 100,
        cert := { m := 584, r := 13 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 566, r := 0, t := 1 }),
        ((2, 9), .pdd (1917 / 500) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((2, 10), .pdd (417 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((2, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((3, 7), .pdd (671 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 8), .pdd (689 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 9), .pdd (177 / 25) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((9, 3), .pdd (237) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((9, 4), .pdd (172) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    },
    {
      lamPrev := 8995500000000000000000,
      nextRow := {
        Rs := [9 / 1000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000],
        ds := [3239 / 10000000, 27559 / 10000000, 4657 / 1250000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000, 53207 / 2500000, 311981 / 10000000],
        B' := 28711 / 100,
        cert := { m := 574, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 566, r := 0, t := 1 }),
        ((2, 9), .pdd (11 / 2) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((2, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((8, 3), .pdd (934) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((8, 4), .pdd (445) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((8, 5), .pdd (323) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    },
    {
      lamPrev := 4158300000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000, 15599 / 500000],
        B' := 28289 / 100,
        cert := { m := 565, r := 39 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 566, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_m4_i0_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid4_thirteen_W_G (some B_mid3_thirteen_W_G) caps_13_w13_2 chain_13_G_m4_i0_r3 = true := by
  decide +kernel

def chain_13_G_m4_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 71182800 / 20417,
  Dcell := 1053,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 16773 / 50,
    cert := { m := 670, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 13 / 500, 3 / 80, 101 / 2000, 67 / 1000, 177 / 2000, 2 / 21],
        ds := [1207 / 10000000, 223 / 500000, 2671 / 1250000, 29207 / 10000000, 9151 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000],
        B' := 8136 / 25,
        cert := { m := 650, r := 22 / 25, t := 6 }
      },
      closures := [
        ((3, 9), .pdd (39 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((4, 8), .pdd (677 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 9), .pdd (863 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 7), .pdd (53 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 8), .pdd (137 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 6), .pdd (14) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 7), .pdd (37 / 2) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 5), .pdd (147 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 6), .pdd (21) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    },
    {
      lamPrev := 1132400000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 97 / 2000, 67 / 1000, 77 / 1000, 181 / 2000, 213 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 10949 / 2500000, 11679 / 2000000, 3893 / 500000, 51907 / 5000000, 138419 / 10000000],
        B' := 7861 / 25,
        cert := { m := 628, r := 22 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((3, 9), .pdd (533 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((4, 7), .pdd (301 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 8), .pdd (183 / 25) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 9), .pdd (889 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 6), .pdd (877 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 7), .pdd (53 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 8), .pdd (129 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 5), .pdd (74 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 6), .pdd (94 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 7), .pdd (114 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 5), .pdd (281 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 6), .pdd (357 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((8, 4), .pdd (182 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((8, 5), .pdd (487 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    },
    {
      lamPrev := 208330000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 103 / 2000, 27 / 400, 351 / 4000, 107 / 1000, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 7721 / 2000000, 25737 / 5000000, 9519 / 1250000, 55063 / 5000000, 29367 / 2000000, 195781 / 10000000],
        B' := 5921 / 20,
        cert := { m := 592, r := 1 / 10, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (86 / 25) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((2, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((3, 8), .pdd (261 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 9), .pdd (601 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((4, 6), .pdd (869 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 7), .pdd (959 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 8), .pdd (109 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 9), .dmax { m := 566, r := 0, t := 1 }),
        ((5, 5), .pdd (147 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 6), .pdd (33 / 2) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 7), .pdd (91 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 8), .pdd (103 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 5), .pdd (243 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 6), .pdd (136 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 7), .pdd (30) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 4), .pdd (183 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 5), .pdd (403 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 6), .pdd (45) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((8, 4), .pdd (298 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((8, 5), .pdd (657 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    },
    {
      lamPrev := 12313000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000, 53207 / 2500000],
        B' := 5723 / 20,
        cert := { m := 572, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 566, r := 0, t := 1 }),
        ((2, 9), .pdd (99 / 20) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((2, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((3, 7), .pdd (52 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 8), .pdd (53 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 9), .dmax { m := 566, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((4, 6), .pdd (229 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 7), .pdd (217 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 8), .pdd (219 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 9), .dmax { m := 566, r := 0, t := 1 }),
        ((5, 5), .pdd (246 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 6), .pdd (443 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 7), .pdd (42) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 8), .dmax { m := 566, r := 0, t := 1 }),
        ((8, 3), .pdd (493) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((8, 4), .pdd (276) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((8, 5), .pdd (220) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    },
    {
      lamPrev := 2682500000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000],
        B' := 14027 / 50,
        cert := { m := 561, r := 2 / 25, t := 2 }
      },
      closures := [
        ((1, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 566, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_m4_i0_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid4_thirteen_W_G (some B_mid3_thirteen_W_G) caps_13_w13_2 chain_13_G_m4_i0_r4 = true := by
  decide +kernel

def chain_13_G_m4_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 3271 / 10,
    cert := { m := 654, r := 1 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 47 / 1000, 31 / 500, 139 / 2000, 181 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 9841 / 2500000, 26243 / 5000000, 34991 / 5000000, 67193 / 5000000],
        B' := 30559 / 100,
        cert := { m := 611, r := 9 / 50, t := 2 }
      },
      closures := [
        ((2, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((3, 9), .pdd (531 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((4, 7), .pdd (301 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 8), .pdd (763 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 9), .pdd (463 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 6), .pdd (217 / 25) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 7), .pdd (58 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 8), .pdd (147 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 5), .pdd (147 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 6), .pdd (101 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 7), .pdd (271 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 5), .pdd (113 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 6), .pdd (154 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    },
    {
      lamPrev := 39650000000000000000000,
      nextRow := {
        Rs := [1 / 125, 51 / 2000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000],
        ds := [2559 / 10000000, 23447 / 10000000, 10413 / 2500000, 55537 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000],
        B' := 7003 / 25,
        cert := { m := 560, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 566, r := 0, t := 1 }),
        ((2, 9), .pdd (193 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((2, 10), .pdd (209 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((2, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((3, 7), .pdd (337 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 8), .pdd (373 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 9), .pdd (204 / 25) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((4, 6), .pdd (25 / 2) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 7), .pdd (14) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 8), .pdd (31 / 2) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 9), .dmax { m := 566, r := 0, t := 1 }),
        ((5, 5), .pdd (227 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 6), .pdd (241 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 7), .pdd (271 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 8), .pdd (30) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 5), .pdd (407 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 6), .pdd (433 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 7), .pdd (243 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 4), .pdd (348 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 5), .pdd (337 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((7, 6), .pdd (717 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_m4_i0_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid4_thirteen_W_G (some B_mid3_thirteen_W_G) caps_13_w13_2 chain_13_G_m4_i0_r5 = true := by
  decide +kernel

def chain_13_G_m4_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 1 / 50, 3 / 80, 27 / 500, 67 / 1000, 351 / 4000],
        ds := [1209 / 10000000, 3697 / 2500000, 1989 / 500000, 663 / 125000, 70721 / 10000000, 128429 / 10000000],
        B' := 5569 / 20,
        cert := { m := 556, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 566, r := 0, t := 1 }),
        ((2, 10), .pdd (389 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((2, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((3, 8), .pdd (152 / 25) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 9), .pdd (689 / 100) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((4, 6), .pdd (216 / 25) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 7), .pdd (103 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 8), .pdd (119 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 9), .dmax { m := 566, r := 0, t := 1 }),
        ((5, 6), .pdd (177 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 7), .pdd (211 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 8), .pdd (243 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 5), .pdd (117 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 6), .pdd (289 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((6, 7), .pdd (343 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_m4_i0_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid4_thirteen_W_G (some B_mid3_thirteen_W_G) caps_13_w13_2 chain_13_G_m4_i0_r6 = true := by
  decide +kernel

def chain_13_G_m4_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 6001 / 20,
    cert := { m := 600, r := 1 / 10, t := 2 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000],
        B' := 13039 / 50,
        cert := { m := 521, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 566, r := 0, t := 1 }),
        ((2, 9), .pdd (257 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((2, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((3, 7), .pdd (21 / 2) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 8), .pdd (11) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 9), .dmax { m := 566, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((4, 6), .pdd (209 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 7), .pdd (109 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 8), .pdd (114 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 9), .dmax { m := 566, r := 0, t := 1 }),
        ((5, 5), .pdd (198 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 6), .pdd (81 / 2) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 7), .pdd (423 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((5, 8), .dmax { m := 566, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_m4_i0_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid4_thirteen_W_G (some B_mid3_thirteen_W_G) caps_13_w13_2 chain_13_G_m4_i0_r7 = true := by
  decide +kernel

def chain_13_G_m4_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 1 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000],
        B' := 13449 / 50,
        cert := { m := 537, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 566, r := 0, t := 1 }),
        ((2, 9), .pdd (253 / 50) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((2, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 566, r := 0, t := 1 }),
        ((3, 7), .pdd (103 / 10) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 8), .pdd (54 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((3, 9), .dmax { m := 566, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 566, r := 0, t := 1 }),
        ((4, 6), .pdd (41 / 2) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 7), .pdd (107 / 5) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 8), .pdd (45 / 2) { m := 572, r := 0, t := 1 } 286 0 0 1),
        ((4, 9), .dmax { m := 566, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_m4_i0_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid4_thirteen_W_G (some B_mid3_thirteen_W_G) caps_13_w13_2 chain_13_G_m4_i0_r8 = true := by
  decide +kernel

private def Wlo_13_G_m4 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_13_G_m4 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 13 / 2

private def capsOf_13_G_m4 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_13_w13_2

private def chainOf_13_G_m4 (iv : Fin 1) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_13_G_m4_i0_r3
  | _, 1 => chain_13_G_m4_i0_r4
  | _, 2 => chain_13_G_m4_i0_r5
  | _, 3 => chain_13_G_m4_i0_r6
  | _, 4 => chain_13_G_m4_i0_r7
  | _, _ => chain_13_G_m4_i0_r8

private def ivList_13_G_m4 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_thirteen_W_G_m4
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13)
    (hprime_divs : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_thirteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 13 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid4_thirteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_thirteen_W_G primes_thirteen_W_G
    276 0 0 1 modulus_thirteen_W_G primes_thirteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_thirteen_W_G.toFinset, q) = NQ_thirteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_thirteen_W_G_eq.symm)
  have hdvd : 360360 * NQ_thirteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_13_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 13) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_thirteen_W_G) (Q := primes_thirteen_W_G.toFinset) (facs := facsBase13)
    (tab := GcdShiftGen.dmaxTable 13) (Mn := StagedCellsLow.sharpM_13)
    (B_mid := B_mid4_thirteen_W_G) (B_prior := (some B_mid3_thirteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_13_ok hdvd GcdShiftGen.checkDmaxTable_13_ok sharpM_13_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_thirteen_W_G_m3 hprev hgenum hprime_divs v hv hprim)
    ivList_13_G_m4 Wlo_13_G_m4 Whi_13_G_m4 capsOf_13_G_m4 (fun _ => Fin 6) chainOf_13_G_m4
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_13_G_m4], by norm_num [Wlo_13_G_m4]; linarith, by norm_num [Whi_13_G_m4]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_13 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · have hrow : effCapG_13 3 a ≤ 63 := effCapG_13_rowCap_3 a hra ha_le
        have hr_eq : (chainOf_13_G_m4 iv ⟨0, by omega⟩).r = 3 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_13_G_m4 iv ⟨0, by omega⟩).Dcell = 63 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 3),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 3) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 3) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_13 4 a ≤ 1053 := effCapG_13_rowCap_4 a hra ha_le
        have hr_eq : (chainOf_13_G_m4 iv ⟨1, by omega⟩).r = 4 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_13_G_m4 iv ⟨1, by omega⟩).Dcell = 1053 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 4),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 4) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 4) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_13 5 a ≤ 13609 := effCapG_13_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_13_G_m4 iv ⟨2, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_13_G_m4 iv ⟨2, by omega⟩).Dcell = 13609 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_13 6 a ≤ 153954 := effCapG_13_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_13_G_m4 iv ⟨3, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_13_G_m4 iv ⟨3, by omega⟩).Dcell = 153954 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_13 7 a ≤ 2464727 := effCapG_13_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_13_G_m4 iv ⟨4, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_13_G_m4 iv ⟨4, by omega⟩).Dcell = 2464727 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_13 8 a ≤ 815730721 := effCapG_13_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_13_G_m4 iv ⟨5, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_13_G_m4 iv ⟨5, by omega⟩).Dcell = 815730721 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_13_G_m4 iv ⟨5, by omega⟩).r = 8 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_13_G_m4 iv ⟨5, by omega⟩).Dcell = 815730721 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 8),
          ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_13_G_m4 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_13_G_m4_i0_r3 from rfl]; dsimp only [chain_13_G_m4_i0_r3]
        exact MultiRankShapeCert.schurW (by omega) (27279 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r3 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G_m4 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_13_G_m4_i0_r4 from rfl]; dsimp only [chain_13_G_m4_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (20417 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G_m4 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_13_G_m4_i0_r5 from rfl]; dsimp only [chain_13_G_m4_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G_m4 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_13_G_m4_i0_r6 from rfl]; dsimp only [chain_13_G_m4_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G_m4 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_13_G_m4_i0_r7 from rfl]; dsimp only [chain_13_G_m4_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G_m4 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_13_G_m4_i0_r8 from rfl]; dsimp only [chain_13_G_m4_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w13_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_G_m4, caps_13_w13_2] using hRle) (by simpa [capsOf_13_G_m4, caps_13_w13_2] using hcap_ne) s hs
      simpa [Whi_13_G_m4] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_13_G_m4_i0_r3_ok
      · exact chain_13_G_m4_i0_r4_ok
      · exact chain_13_G_m4_i0_r5_ok
      · exact chain_13_G_m4_i0_r6_ok
      · exact chain_13_G_m4_i0_r7_ok
      · exact chain_13_G_m4_i0_r8_ok

def B_mid5_thirteen_W_G : ℚ := 282

def chain_13_G_m5_i0_r0 : WIntervalChainRat := {
  r := 0,
  X := 338 / 401,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
    B' := 33981 / 100,
    cert := { m := 679, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 40555000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 51 / 2000, 3 / 80, 13 / 250, 67 / 1000, 181 / 2000, 2 / 21, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 223 / 500000, 20339 / 10000000, 7559 / 2500000, 11823 / 2500000, 63057 / 10000000, 21019 / 2500000, 56051 / 5000000, 149191 / 5000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 32979 / 100,
        cert := { m := 659, r := 29 / 50, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (53 / 20) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .pdd (317 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 8), .pdd (231 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .pdd (287 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 6), .pdd (237 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (337 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .pdd (443 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 6), .pdd (35 / 4) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 7), .pdd (62 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 5), .pdd (31 / 4) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 6), .pdd (62 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 8678200000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 101 / 2000, 67 / 1000, 167 / 2000, 181 / 2000, 231 / 2000, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 11363 / 2500000, 60603 / 10000000, 16161 / 2000000, 107741 / 10000000, 28731 / 2000000, 9577 / 500000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 16023 / 50,
        cert := { m := 640, r := 23 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 9), .pdd (177 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 7), .pdd (383 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 8), .pdd (118 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .pdd (559 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 6), .pdd (273 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (357 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .pdd (881 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 5), .pdd (139 / 20) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 6), .pdd (989 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 7), .pdd (129 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 4), .pdd (67 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 5), .pdd (43 / 2) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 2067100000000000000000000,
      nextRow := {
        Rs := [1 / 182, 33 / 2000, 3 / 80, 53 / 1000, 69 / 1000, 181 / 2000, 111 / 1000, 63 / 500, 9 / 70, 5 / 28, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 9681 / 10000000, 3339 / 1000000, 1113 / 250000, 371 / 62500, 79147 / 10000000, 10553 / 1000000, 140707 / 10000000, 18761 / 1000000, 38389 / 625000, 1468107 / 10000000, 2301357 / 5000000],
        B' := 7903 / 25,
        cert := { m := 632, r := 6 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (241 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 8), .pdd (331 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 9), .pdd (15 / 4) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (471 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 7), .pdd (57 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 8), .pdd (663 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .pdd (751 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 5), .pdd (701 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 6), .pdd (447 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (54 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .pdd (63 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 5), .pdd (113 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 6), .pdd (72 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 7), .pdd (87 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 4), .pdd (133 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 5), .pdd (91 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 6), .pdd (116 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 4), .pdd (237 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 5), .pdd (162 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 1059900000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 9 / 160, 147 / 2000, 181 / 2000, 457 / 4000, 63 / 500, 7 / 50, 181 / 1000, 11 / 42, 3 / 7],
        ds := [1207 / 10000000, 1479 / 1000000, 39431 / 10000000, 2103 / 400000, 701 / 100000, 93467 / 10000000, 124623 / 10000000, 33233 / 2000000, 110777 / 5000000, 526387 / 10000000, 71659 / 500000, 2301357 / 5000000],
        B' := 7674 / 25,
        cert := { m := 613, r := 23 / 25, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (49 / 20) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (559 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 7), .pdd (163 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 8), .pdd (369 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((5, 5), .pdd (17 / 2) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 6), .pdd (103 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (12) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .pdd (68 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 4), .pdd (181 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 5), .pdd (23) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 6), .pdd (279 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((9, 3), .pdd (242 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((9, 4), .pdd (309 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((10, 3), .pdd (241 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 258880000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 53 / 2000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 557 / 4000, 169 / 1000, 37 / 200, 11 / 42, 3 / 7],
        ds := [1209 / 10000000, 26877 / 10000000, 1249 / 312500, 29247 / 5000000, 44759 / 5000000, 119559 / 10000000, 39853 / 2500000, 4251 / 200000, 283401 / 10000000, 94467 / 2500000, 687313 / 5000000, 2301357 / 5000000],
        B' := 7418 / 25,
        cert := { m := 593, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 9), .pdd (66 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 10), .pdd (277 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 7), .pdd (253 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 8), .pdd (541 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 9), .pdd (573 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((6, 4), .pdd (51 / 2) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 5), .pdd (138 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 6), .pdd (30) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 7), .pdd (65 / 2) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 3), .pdd (299 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 4), .pdd (292 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 5), .pdd (631 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((9, 3), .pdd (78) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((9, 4), .pdd (761 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((10, 3), .pdd (130) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 53575000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 557 / 4000, 169 / 1000, 377 / 2000, 11 / 42, 3 / 7],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 29247 / 5000000, 44759 / 5000000, 124981 / 10000000, 83321 / 5000000, 22219 / 1000000, 148127 / 5000000, 197503 / 5000000, 1322341 / 10000000, 2301357 / 5000000],
        B' := 1454 / 5,
        cert := { m := 581, r := 3 / 5, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 9), .pdd (19 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((10, 2), .pdd (1160) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((10, 3), .pdd (402) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 21555000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 557 / 4000, 169 / 1000, 103 / 500, 11 / 42, 3 / 7],
        ds := [3609 / 10000000, 27189 / 10000000, 4657 / 1250000, 29247 / 5000000, 44759 / 5000000, 127999 / 10000000, 89001 / 5000000, 126737 / 5000000, 18339 / 500000, 8671 / 156250, 1046219 / 10000000, 2301357 / 5000000],
        B' := 28529 / 100,
        cert := { m := 570, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 564, r := 0, t := 1 }),
        ((10, 2), .pdd (2400) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((10, 3), .pdd (587) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 9228900000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 557 / 4000, 169 / 1000, 103 / 500, 11 / 42, 3 / 7],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 5849 / 1000000, 8951 / 1000000, 12799 / 1000000, 89 / 5000, 25347 / 1000000, 18339 / 500000, 27747 / 500000, 104621 / 1000000, 460271 / 1000000],
        B' := 28167 / 100,
        cert := { m := 563, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 564, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_m5_i0_r0_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid5_thirteen_W_G (some B_mid4_thirteen_W_G) caps_13_w2_1 chain_13_G_m5_i0_r0 = true := by
  decide +kernel

def chain_13_G_m5_i1_r3 : WIntervalChainRat := {
  r := 3,
  X := 2129400 / 22193,
  Dcell := 63,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 16747 / 50,
    cert := { m := 669, r := 22 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 10605000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 23 / 1000, 3 / 80, 101 / 2000, 67 / 1000, 7 / 80, 2 / 21, 9 / 70],
        ds := [1207 / 10000000, 223 / 500000, 15489 / 10000000, 17323 / 5000000, 9239 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000, 149191 / 5000000],
        B' := 8146 / 25,
        cert := { m := 651, r := 17 / 25, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (133 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 8), .pdd (411 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .pdd (259 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (311 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .pdd (83 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 6), .pdd (749 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 7), .pdd (109 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 5), .pdd (699 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 6), .pdd (23 / 2) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 2615400000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 23 / 500, 129 / 2000, 37 / 500, 181 / 2000, 207 / 2000, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 41183 / 10000000, 54911 / 10000000, 14643 / 2000000, 4881 / 500000, 1627 / 125000, 232711 / 10000000],
        B' := 31753 / 100,
        cert := { m := 635, r := 3 / 50, t := 2 }
      },
      closures := [
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 9), .pdd (77 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 7), .pdd (73 / 20) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 8), .pdd (23 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .pdd (277 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 6), .pdd (237 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (319 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .pdd (161 / 20) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 5), .pdd (697 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 6), .pdd (103 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 7), .pdd (139 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 5), .pdd (61 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 6), .pdd (18) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 4), .pdd (133 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 5), .pdd (114 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 728500000000000000000000,
      nextRow := {
        Rs := [1 / 182, 29 / 2000, 67 / 2000, 101 / 2000, 67 / 1000, 351 / 4000, 47 / 500, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7201 / 10000000, 8379 / 2500000, 44689 / 10000000, 29793 / 5000000, 79449 / 10000000, 26483 / 2500000, 141243 / 10000000, 7533 / 400000],
        B' := 313,
        cert := { m := 626, r := 0, t := 1 }
      },
      closures := [
        ((2, 10), .pdd (119 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 8), .pdd (61 / 20) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 9), .pdd (353 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 7), .pdd (97 / 20) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 8), .pdd (581 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .pdd (168 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 6), .pdd (36 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (181 / 20) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .pdd (54 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 5), .pdd (218 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 6), .pdd (117 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 7), .pdd (74 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 4), .pdd (67 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 5), .pdd (99 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 6), .pdd (267 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 4), .pdd (79 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 5), .pdd (47 / 2) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 362790000000000000000000,
      nextRow := {
        Rs := [1 / 182, 9 / 500, 3 / 80, 21 / 400, 69 / 1000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 11751 / 10000000, 33283 / 10000000, 22189 / 5000000, 59171 / 10000000, 15779 / 2000000, 52597 / 5000000, 140259 / 10000000, 187013 / 10000000],
        B' := 31013 / 100,
        cert := { m := 620, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (12 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 8), .pdd (33 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 9), .pdd (187 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (119 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 7), .pdd (144 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 8), .pdd (67 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((5, 5), .pdd (349 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 6), .pdd (891 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (54 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .pdd (63 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 4), .pdd (29 / 2) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 5), .pdd (99 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 6), .pdd (253 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 233470000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 53 / 400],
        ds := [1207 / 10000000, 1479 / 1000000, 35233 / 10000000, 23489 / 5000000, 31319 / 5000000, 41759 / 5000000, 55679 / 5000000, 74239 / 5000000, 197971 / 10000000],
        B' := 6121 / 20,
        cert := { m := 612, r := 1 / 10, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (123 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (26 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 7), .pdd (123 / 20) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 8), .pdd (703 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((5, 5), .pdd (204 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 6), .pdd (101 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (119 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .pdd (68 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((9, 3), .pdd (963 / 20) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((9, 4), .pdd (321 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 124520000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 1 / 50, 41 / 1000, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 77 / 500],
        ds := [1209 / 10000000, 3697 / 2500000, 44671 / 10000000, 29781 / 5000000, 9927 / 1250000, 105889 / 10000000, 70593 / 5000000, 23531 / 1250000, 9799 / 312500],
        B' := 29379 / 100,
        cert := { m := 587, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 7), .pdd (183 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 8), .pdd (102 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 9), .pdd (223 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((9, 3), .pdd (483 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((9, 4), .pdd (286 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 18898000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000, 53207 / 2500000, 311981 / 10000000],
        B' := 28533 / 100,
        cert := { m := 570, r := 33 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 7), .pdd (671 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 8), .pdd (173 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 9), .pdd (357 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((8, 3), .pdd (141) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 4), .pdd (117) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 5), .pdd (115) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((9, 3), .pdd (191) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((9, 4), .pdd (158) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 5144100000000000000000,
      nextRow := {
        Rs := [23 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000],
        ds := [33 / 62500, 51 / 20000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000, 15599 / 500000],
        B' := 7032 / 25,
        cert := { m := 562, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (217 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((1, 12), .dmax { m := 564, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_m5_i1_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid5_thirteen_W_G (some B_mid4_thirteen_W_G) caps_13_w13_2 chain_13_G_m5_i1_r3 = true := by
  decide +kernel

def chain_13_G_m5_i1_r4 : WIntervalChainRat := {
  r := 4,
  X := 7909200 / 2681,
  Dcell := 1053,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 16719 / 50,
    cert := { m := 668, r := 19 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 53 / 2000, 3 / 80, 101 / 2000, 67 / 1000, 181 / 2000, 2 / 21],
        ds := [1207 / 10000000, 223 / 500000, 867 / 400000, 289 / 100000, 9151 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000],
        B' := 32433 / 100,
        cert := { m := 648, r := 33 / 50, t := 6 }
      },
      closures := [
        ((3, 9), .pdd (267 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 8), .pdd (449 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .pdd (301 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (164 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .pdd (907 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 6), .pdd (399 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 7), .pdd (23 / 2) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 5), .pdd (347 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 6), .pdd (113 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 1128200000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 99 / 2000, 67 / 1000, 79 / 1000, 181 / 2000, 11 / 100],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 22851 / 5000000, 7617 / 1250000, 81249 / 10000000, 27083 / 2500000, 78187 / 5000000],
        B' := 6229 / 20,
        cert := { m := 622, r := 9 / 10, t := 6 }
      },
      closures := [
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 9), .pdd (93 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 7), .pdd (91 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 8), .pdd (473 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .pdd (603 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 6), .pdd (499 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (661 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .pdd (429 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 5), .pdd (701 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 6), .pdd (101 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 7), .pdd (67 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 4), .pdd (67 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 5), .pdd (111 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 155520000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 60021 / 10000000, 20007 / 2500000, 21341 / 2000000, 71137 / 5000000, 189699 / 10000000],
        B' := 29399 / 100,
        cert := { m := 587, r := 49 / 50, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (267 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 8), .pdd (377 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 9), .pdd (113 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (497 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 7), .pdd (591 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 8), .pdd (177 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((5, 5), .pdd (193 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 6), .pdd (481 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (57 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .pdd (137 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 5), .pdd (69 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 6), .pdd (173 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 7), .pdd (41 / 2) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 4), .pdd (173 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 5), .pdd (229 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 6), .pdd (143 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 4), .pdd (141 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 5), .pdd (373 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 10596000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000, 53207 / 2500000],
        B' := 14253 / 50,
        cert := { m := 570, r := 3 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 9), .pdd (359 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 7), .pdd (341 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 8), .pdd (183 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((8, 3), .pdd (147) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 4), .pdd (121) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((8, 5), .pdd (117) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 2682500000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000],
        B' := 5589 / 20,
        cert := { m := 558, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 564, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_m5_i1_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid5_thirteen_W_G (some B_mid4_thirteen_W_G) caps_13_w13_2 chain_13_G_m5_i1_r4 = true := by
  decide +kernel

def chain_13_G_m5_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 3271 / 10,
    cert := { m := 654, r := 1 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 6 / 125, 127 / 2000, 71 / 1000, 181 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8283 / 2000000, 2761 / 500000, 73627 / 10000000, 125957 / 10000000],
        B' := 15251 / 50,
        cert := { m := 610, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 9), .pdd (371 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 7), .pdd (3637 / 1000) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 8), .pdd (123 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .pdd (627 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 6), .pdd (473 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (139 / 20) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .pdd (939 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 5), .pdd (351 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 6), .pdd (11) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 7), .pdd (161 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 5), .pdd (56 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 6), .pdd (35 / 2) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    },
    {
      lamPrev := 36326000000000000000000,
      nextRow := {
        Rs := [1 / 125, 27 / 1000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000],
        ds := [2559 / 10000000, 26597 / 10000000, 19449 / 5000000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000],
        B' := 27979 / 100,
        cert := { m := 559, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 9), .pdd (66 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 10), .pdd (297 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 7), .pdd (431 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 8), .pdd (127 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 9), .pdd (291 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (733 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 7), .pdd (179 / 20) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 8), .pdd (21 / 2) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((5, 5), .pdd (59 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 6), .pdd (71 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (173 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .pdd (102 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 5), .pdd (211 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 6), .pdd (127 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 7), .pdd (311 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 4), .pdd (147 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 5), .pdd (349 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((7, 6), .pdd (421 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_m5_i1_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid5_thirteen_W_G (some B_mid4_thirteen_W_G) caps_13_w13_2 chain_13_G_m5_i1_r5 = true := by
  decide +kernel

def chain_13_G_m5_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 17 / 250, 351 / 4000],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 11031 / 2000000, 73541 / 10000000, 12303 / 1000000],
        B' := 6954 / 25,
        cert := { m := 556, r := 8 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (141 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 8), .pdd (101 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 9), .pdd (24 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (118 / 25) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 7), .pdd (123 / 20) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 8), .pdd (379 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((5, 5), .pdd (697 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 6), .pdd (981 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (64 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .pdd (157 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 5), .pdd (117 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 6), .pdd (82 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((6, 7), .pdd (213 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_m5_i1_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid5_thirteen_W_G (some B_mid4_thirteen_W_G) caps_13_w13_2 chain_13_G_m5_i1_r6 = true := by
  decide +kernel

def chain_13_G_m5_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 6001 / 20,
    cert := { m := 600, r := 1 / 10, t := 2 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000],
        B' := 13039 / 50,
        cert := { m := 521, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 9), .pdd (179 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 7), .pdd (327 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 8), .pdd (731 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (119 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 7), .pdd (68 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 8), .pdd (76 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((5, 5), .pdd (197 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 6), .pdd (23) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 7), .pdd (263 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((5, 8), .dmax { m := 564, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_m5_i1_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid5_thirteen_W_G (some B_mid4_thirteen_W_G) caps_13_w13_2 chain_13_G_m5_i1_r7 = true := by
  decide +kernel

def chain_13_G_m5_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000],
        B' := 13449 / 50,
        cert := { m := 537, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 9), .pdd (353 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((2, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 7), .pdd (321 / 50) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 8), .pdd (719 / 100) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((3, 9), .dmax { m := 564, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 564, r := 0, t := 1 }),
        ((4, 6), .pdd (58 / 5) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 7), .pdd (133 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 8), .pdd (149 / 10) { m := 566, r := 0, t := 1 } 283 0 0 1),
        ((4, 9), .dmax { m := 564, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_m5_i1_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_mid5_thirteen_W_G (some B_mid4_thirteen_W_G) caps_13_w13_2 chain_13_G_m5_i1_r8 = true := by
  decide +kernel

private def Wlo_13_G_m5 (iv : Fin 2) : ℚ := match iv.1 with | 0 => 1 / 2 | _ => 2
private def Whi_13_G_m5 (iv : Fin 2) : ℚ := match iv.1 with | 0 => 2 | _ => 13 / 2
private def capsOf_13_G_m5 (iv : Fin 2) : List ℚ := match iv.1 with | 0 => caps_13_w2_1 | _ => caps_13_w13_2
private abbrev Cell_13_G_m5 (iv : Fin 2) : Type := match iv.1 with | 0 => Unit | _ => Fin 6
private def chainOf_13_G_m5 (iv : Fin 2) : Cell_13_G_m5 iv → WIntervalChainRat :=
  match iv with
  | ⟨0, _⟩ => fun _ => chain_13_G_m5_i0_r0
  | ⟨1, _⟩ => fun c => match c.1 with
      | 0 => chain_13_G_m5_i1_r3
      | 1 => chain_13_G_m5_i1_r4
      | 2 => chain_13_G_m5_i1_r5
      | 3 => chain_13_G_m5_i1_r6
      | 4 => chain_13_G_m5_i1_r7
      | _ => chain_13_G_m5_i1_r8
private def ivList_13_G_m5 : List (Fin 2) := List.finRange 2

private theorem log_speedProd_lt_thirteen_W_G_m5
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13)
    (hprime_divs : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_thirteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 13 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid5_thirteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_thirteen_W_G primes_thirteen_W_G
    276 0 0 1 modulus_thirteen_W_G primes_thirteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_thirteen_W_G.toFinset, q) = NQ_thirteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_thirteen_W_G_eq.symm)
  have hdvd : 360360 * NQ_thirteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_13_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 13) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 360360) (N_Q := NQ_thirteen_W_G) (Q := primes_thirteen_W_G.toFinset) (facs := facsBase13)
    (tab := GcdShiftGen.dmaxTable 13) (Mn := StagedCellsLow.sharpM_13)
    (B_mid := B_mid5_thirteen_W_G) (B_prior := (some B_mid4_thirteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_13_ok hdvd GcdShiftGen.checkDmaxTable_13_ok sharpM_13_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_thirteen_W_G_m4 hprev hgenum hprime_divs v hv hprim)
    ivList_13_G_m5 Wlo_13_G_m5 Whi_13_G_m5 capsOf_13_G_m5 Cell_13_G_m5 chainOf_13_G_m5
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (2 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_13_G_m5], by norm_num [Wlo_13_G_m5]; linarith, by norm_num [Whi_13_G_m5]; linarith⟩
    · push Not at h0
      exact ⟨⟨1, by omega⟩, by simp [ivList_13_G_m5], by norm_num [Wlo_13_G_m5]; linarith, by norm_num [Whi_13_G_m5]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · exact ⟨rfl, rfl⟩
    · rcases c with ⟨ck, hck⟩; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · dsimp only [Cell_13_G_m5, chainOf_13_G_m5, chain_13_G_m5_i0_r0]
      refine ⟨(), fun k => Fin.elim0 k, linearIndependent_empty_type, fun k => Fin.elim0 k, ?_⟩
      exact le_of_eq (Matrix.det_fin_zero.trans Nat.cast_one.symm)
    · have hpart := exists_dual_basis_genum_13 hprev hgenum hv
      rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
      · interval_cases r
        · have hrow : effCapG_13 3 a ≤ 63 := effCapG_13_rowCap_3 a hra ha_le
          have hr_eq : (chainOf_13_G_m5 ⟨1, hiv⟩ ⟨0, by omega⟩).r = 3 := rfl
          have hDc_eq : (chainOf_13_G_m5 ⟨1, hiv⟩ ⟨0, by omega⟩).Dcell = 63 := rfl
          refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k), hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq), fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
          rw [hDc_eq]
          have hM : ∀ {r' : ℕ} (heq : r' = 3), ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) * (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det = ((Matrix.of fun (k : Fin 3) (s : Fin 13) => (h k s : ℝ)) * (Matrix.of fun (k : Fin 3) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by intro r' heq; cases heq; rfl
          rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
        · have hrow : effCapG_13 4 a ≤ 1053 := effCapG_13_rowCap_4 a hra ha_le
          have hr_eq : (chainOf_13_G_m5 ⟨1, hiv⟩ ⟨1, by omega⟩).r = 4 := rfl
          have hDc_eq : (chainOf_13_G_m5 ⟨1, hiv⟩ ⟨1, by omega⟩).Dcell = 1053 := rfl
          refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k), hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq), fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
          rw [hDc_eq]
          have hM : ∀ {r' : ℕ} (heq : r' = 4), ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) * (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det = ((Matrix.of fun (k : Fin 4) (s : Fin 13) => (h k s : ℝ)) * (Matrix.of fun (k : Fin 4) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by intro r' heq; cases heq; rfl
          rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
        · have hrow : effCapG_13 5 a ≤ 13609 := effCapG_13_rowCap_5 a hra ha_le
          have hr_eq : (chainOf_13_G_m5 ⟨1, hiv⟩ ⟨2, by omega⟩).r = 5 := rfl
          have hDc_eq : (chainOf_13_G_m5 ⟨1, hiv⟩ ⟨2, by omega⟩).Dcell = 13609 := rfl
          refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k), hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq), fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
          rw [hDc_eq]
          have hM : ∀ {r' : ℕ} (heq : r' = 5), ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) * (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det = ((Matrix.of fun (k : Fin 5) (s : Fin 13) => (h k s : ℝ)) * (Matrix.of fun (k : Fin 5) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by intro r' heq; cases heq; rfl
          rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
        · have hrow : effCapG_13 6 a ≤ 153954 := effCapG_13_rowCap_6 a hra ha_le
          have hr_eq : (chainOf_13_G_m5 ⟨1, hiv⟩ ⟨3, by omega⟩).r = 6 := rfl
          have hDc_eq : (chainOf_13_G_m5 ⟨1, hiv⟩ ⟨3, by omega⟩).Dcell = 153954 := rfl
          refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k), hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq), fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
          rw [hDc_eq]
          have hM : ∀ {r' : ℕ} (heq : r' = 6), ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) * (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det = ((Matrix.of fun (k : Fin 6) (s : Fin 13) => (h k s : ℝ)) * (Matrix.of fun (k : Fin 6) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by intro r' heq; cases heq; rfl
          rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
        · have hrow : effCapG_13 7 a ≤ 2464727 := effCapG_13_rowCap_7 a hra ha_le
          have hr_eq : (chainOf_13_G_m5 ⟨1, hiv⟩ ⟨4, by omega⟩).r = 7 := rfl
          have hDc_eq : (chainOf_13_G_m5 ⟨1, hiv⟩ ⟨4, by omega⟩).Dcell = 2464727 := rfl
          refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k), hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq), fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
          rw [hDc_eq]
          have hM : ∀ {r' : ℕ} (heq : r' = 7), ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) * (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det = ((Matrix.of fun (k : Fin 7) (s : Fin 13) => (h k s : ℝ)) * (Matrix.of fun (k : Fin 7) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by intro r' heq; cases heq; rfl
          rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
        · have hrow : effCapG_13 8 a ≤ 815730721 := effCapG_13_rowCap_8 a hra ha_le
          have hr_eq : (chainOf_13_G_m5 ⟨1, hiv⟩ ⟨5, by omega⟩).r = 8 := rfl
          have hDc_eq : (chainOf_13_G_m5 ⟨1, hiv⟩ ⟨5, by omega⟩).Dcell = 815730721 := rfl
          refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k), hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq), fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
          rw [hDc_eq]
          have hM : ∀ {r' : ℕ} (heq : r' = 8), ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) * (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det = ((Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ)) * (Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by intro r' heq; cases heq; rfl
          rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hr_eq : (chainOf_13_G_m5 ⟨1, hiv⟩ ⟨5, by omega⟩).r = 8 := rfl
        have hDc_eq : (chainOf_13_G_m5 ⟨1, hiv⟩ ⟨5, by omega⟩).Dcell = 815730721 := rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k), hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq), fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8), ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) * (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det = ((Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ)) * (Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · dsimp only [chainOf_13_G_m5, chain_13_G_m5_i0_r0]
      exact MultiRankShapeCert.r0 rfl rfl (802) (by norm_num) (by norm_num) (fun v' hv' k₀ hmax _ => h0_shape_thirteen_802 v' hv' k₀ hmax)
    · rcases c with ⟨ck, hck⟩
      interval_cases ck
      · rw [show chainOf_13_G_m5 ⟨1, hiv⟩ ⟨0, hck⟩ = chain_13_G_m5_i1_r3 from rfl]; dsimp only [chain_13_G_m5_i1_r3]
        exact MultiRankShapeCert.directW (by omega) (22193 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r3_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G_m5 ⟨1, hiv⟩ ⟨1, hck⟩ = chain_13_G_m5_i1_r4 from rfl]; dsimp only [chain_13_G_m5_i1_r4]
        exact MultiRankShapeCert.schurW (by omega) (24129 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_13_r4_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G_m5 ⟨1, hiv⟩ ⟨2, hck⟩ = chain_13_G_m5_i1_r5 from rfl]; dsimp only [chain_13_G_m5_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G_m5 ⟨1, hiv⟩ ⟨3, hck⟩ = chain_13_G_m5_i1_r6 from rfl]; dsimp only [chain_13_G_m5_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G_m5 ⟨1, hiv⟩ ⟨4, hck⟩ = chain_13_G_m5_i1_r7 from rfl]; dsimp only [chain_13_G_m5_i1_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G_m5 ⟨1, hiv⟩ ⟨5, hck⟩ = chain_13_G_m5_i1_r8 from rfl]; dsimp only [chain_13_G_m5_i1_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w2_1_ok j hj1 hjle R hR0 (by simpa [capsOf_13_G_m5, caps_13_w2_1] using hRle) (by simpa [capsOf_13_G_m5, caps_13_w2_1] using hcap_ne) s hs
      simpa [Whi_13_G_m5] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w13_2_ok j hj1 hjle R hR0 (by simpa [capsOf_13_G_m5, caps_13_w13_2] using hRle) (by simpa [capsOf_13_G_m5, caps_13_w13_2] using hcap_ne) s hs
      simpa [Whi_13_G_m5] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · exact chain_13_G_m5_i0_r0_ok
    · rcases c with ⟨ck, hck⟩
      interval_cases ck
      · exact chain_13_G_m5_i1_r3_ok
      · exact chain_13_G_m5_i1_r4_ok
      · exact chain_13_G_m5_i1_r5_ok
      · exact chain_13_G_m5_i1_r6_ok
      · exact chain_13_G_m5_i1_r7_ok
      · exact chain_13_G_m5_i1_r8_ok

def chain_13_G_i0_r3 : WIntervalChainRat := {
  r := 3,
  X := 67600 / 433,
  Dcell := 63,
  W_lo := 1 / 2,
  W_hi := 5 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 67619 / 200,
    cert := { m := 676, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 10605000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 23 / 1000, 3 / 80, 101 / 2000, 67 / 1000, 11 / 125, 2 / 21, 9 / 70],
        ds := [1207 / 10000000, 223 / 500000, 15489 / 10000000, 17323 / 5000000, 9239 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000, 149191 / 5000000],
        B' := 329,
        cert := { m := 658, r := 0, t := 1 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (153 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (359 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (459 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (531 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (181 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (621 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (929 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (941 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2615400000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 23 / 500, 13 / 200, 149 / 2000, 181 / 2000, 209 / 2000, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000, 28049 / 1250000],
        B' := 64051 / 200,
        cert := { m := 640, r := 51 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (171 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (401 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (123 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (269 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (693 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (109 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (169 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (117 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (149 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (477 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (88 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 681130000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 200, 69 / 2000, 101 / 2000, 67 / 1000, 181 / 2000, 97 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7791 / 10000000, 16743 / 5000000, 44649 / 10000000, 14883 / 2500000, 79377 / 10000000, 105837 / 10000000, 35279 / 2500000, 37631 / 2000000],
        B' := 31569 / 100,
        cert := { m := 631, r := 19 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (53 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (263 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (373 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (423 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (129 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (303 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (153 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (789 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (167 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (187 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (237 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (15) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (21) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (96 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 337440000000000000000000,
      nextRow := {
        Rs := [1 / 182, 37 / 2000, 3 / 80, 27 / 500, 71 / 1000, 181 / 2000, 57 / 500, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 12481 / 10000000, 16623 / 5000000, 5541 / 1250000, 1847 / 312500, 39403 / 5000000, 4203 / 400000, 140101 / 10000000, 93401 / 5000000],
        B' := 62591 / 200,
        cert := { m := 625, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (43 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (147 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (169 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (389 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (121 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (287 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (659 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (136 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (361 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (224 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (53 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (238 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (139 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (37 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 221550000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 233 / 4000, 61 / 800, 181 / 2000, 19 / 160, 63 / 500, 273 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 37443 / 10000000, 1997 / 400000, 66567 / 10000000, 22189 / 2500000, 59171 / 5000000, 15779 / 1000000, 210387 / 10000000],
        B' := 7661 / 25,
        cert := { m := 612, r := 22 / 25, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (411 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (499 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (291 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (659 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (581 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (747 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (907 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (53 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (109 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (76 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (98 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (293 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (222 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 81336000000000000000000,
      nextRow := {
        Rs := [1 / 182, 43 / 2000, 167 / 4000, 233 / 4000, 61 / 800, 77 / 800, 19 / 160, 261 / 2000, 87 / 500],
        ds := [1207 / 10000000, 27 / 15625, 47823 / 10000000, 12753 / 2000000, 4251 / 500000, 113361 / 10000000, 37787 / 2500000, 201531 / 10000000, 529777 / 10000000],
        B' := 57977 / 200,
        cert := { m := 579, r := 77 / 100, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (267 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (88 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (197 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (108 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (62 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (77 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (92 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (211 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 3), .pdd (147 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (369 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (229 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (146 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (183 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 6368700000000000000000,
      nextRow := {
        Rs := [1 / 100, 111 / 4000, 167 / 4000, 233 / 4000, 61 / 800, 77 / 800, 19 / 160, 579 / 4000, 22 / 125],
        ds := [3999 / 10000000, 26799 / 10000000, 9729 / 2500000, 65993 / 10000000, 9683 / 1000000, 68993 / 5000000, 4837 / 250000, 68503 / 2500000, 400897 / 10000000],
        B' := 55289 / 200,
        cert := { m := 552, r := 89 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (99 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (371 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((8, 3), .pdd (152) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (117) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (109) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (194) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (150) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 806050000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 167 / 4000, 233 / 4000, 61 / 800, 77 / 800, 19 / 160, 579 / 4000, 22 / 125],
        ds := [783 / 1000000, 287 / 125000, 3891 / 1000000, 6599 / 1000000, 9683 / 1000000, 6899 / 500000, 4837 / 250000, 27401 / 1000000, 40089 / 1000000],
        B' := 54617 / 200,
        cert := { m := 546, r := 17 / 100, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (36 / 25) { m := 552, r := 0, t := 1 } 277 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i0_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w5_4 chain_13_G_i0_r3 = true := by
  decide +kernel

def chain_13_G_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 71182800 / 20417,
  Dcell := 1053,
  W_lo := 1 / 2,
  W_hi := 5 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 16773 / 50,
    cert := { m := 670, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 53 / 2000, 3 / 80, 101 / 2000, 67 / 1000, 181 / 2000, 2 / 21],
        ds := [1207 / 10000000, 223 / 500000, 867 / 400000, 289 / 100000, 9151 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000],
        B' := 65083 / 200,
        cert := { m := 650, r := 83 / 100, t := 6 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (61 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (98 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (267 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (28 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (791 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (981 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (11 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (937 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1128200000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 99 / 2000, 67 / 1000, 2 / 25, 181 / 2000, 223 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 22851 / 5000000, 7617 / 1250000, 81249 / 10000000, 27083 / 2500000, 169663 / 10000000],
        B' := 62401 / 200,
        cert := { m := 624, r := 1 / 100, t := 2 }
      },
      closures := [
        ((2, 11), .pdd (121 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (33 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (103 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (107 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (207 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (141 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (749 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (541 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (819 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (951 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 143340000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 233 / 4000, 61 / 800, 181 / 2000, 19 / 160, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 60021 / 10000000, 20007 / 2500000, 21341 / 2000000, 71137 / 5000000, 189699 / 10000000],
        B' := 11803 / 40,
        cert := { m := 590, r := 3 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (61 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (84 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (409 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (397 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (121 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (59 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (717 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (557 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (721 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (44 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (107 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (107 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (69 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (52 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (73 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (189 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (109 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (307 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 10596000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 167 / 4000, 233 / 4000, 61 / 800, 77 / 800, 19 / 160, 579 / 4000],
        ds := [2559 / 10000000, 28239 / 10000000, 9729 / 2500000, 65993 / 10000000, 9683 / 1000000, 68993 / 5000000, 4837 / 250000, 68503 / 2500000],
        B' := 27829 / 100,
        cert := { m := 556, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (351 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (23 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (63 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (141 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (293 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (307 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (163 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (69 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 3), .pdd (346 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (651 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (681 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 801000000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 167 / 4000, 233 / 4000, 61 / 800, 77 / 800, 19 / 160, 579 / 4000],
        ds := [783 / 1000000, 287 / 125000, 3891 / 1000000, 6599 / 1000000, 9683 / 1000000, 6899 / 500000, 4837 / 250000, 27401 / 1000000],
        B' := 54473 / 200,
        cert := { m := 544, r := 73 / 100, t := 6 }
      },
      closures := [
        ((1, 10), .pdd (173 / 100) { m := 556, r := 0, t := 1 } 279 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i0_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w5_4 chain_13_G_i0_r4 = true := by
  decide +kernel

def chain_13_G_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 1 / 2,
  W_hi := 5 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 65419 / 200,
    cert := { m := 654, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 6 / 125, 8 / 125, 9 / 125, 181 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 21403 / 5000000, 2283 / 400000, 761 / 100000, 120237 / 10000000],
        B' := 12187 / 40,
        cert := { m := 609, r := 7 / 20, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (241 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (31 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (139 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (193 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (117 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (202 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (2701 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (881 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (133 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (89 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (29 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 34463000000000000000000,
      nextRow := {
        Rs := [3 / 500, 111 / 4000, 167 / 4000, 233 / 4000, 61 / 800, 77 / 800, 19 / 160],
        ds := [1439 / 10000000, 1463 / 500000, 19507 / 5000000, 65993 / 10000000, 9683 / 1000000, 68993 / 5000000, 4837 / 250000],
        B' := 27697 / 100,
        cert := { m := 553, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (53 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (37 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (111 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (517 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (579 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (363 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (218 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (419 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (21 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (66 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (159 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (111 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (141 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (177 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (111 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (173 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (22) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (138 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 485620000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 167 / 4000, 233 / 4000, 61 / 800, 77 / 800, 19 / 160],
        ds := [783 / 1000000, 287 / 125000, 3891 / 1000000, 6599 / 1000000, 9683 / 1000000, 6899 / 500000, 4837 / 250000],
        B' := 5351 / 20,
        cert := { m := 535, r := 1 / 10, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (83 / 50) { m := 553, r := 0, t := 1 } 277 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i0_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w5_4 chain_13_G_i0_r5 = true := by
  decide +kernel

def chain_13_G_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 1 / 2,
  W_hi := 5 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 7 / 125, 137 / 2000, 181 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 2253 / 400000, 75101 / 10000000, 69953 / 5000000],
        B' := 5541 / 20,
        cert := { m := 554, r := 1 / 10, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (253 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (88 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (213 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (193 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (259 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (653 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (79 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (401 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (54 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (68 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (867 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (127 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (171 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 362100000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 167 / 4000, 233 / 4000, 61 / 800, 77 / 800],
        ds := [783 / 1000000, 287 / 125000, 3891 / 1000000, 6599 / 1000000, 9683 / 1000000, 6899 / 500000],
        B' := 51933 / 200,
        cert := { m := 519, r := 33 / 100, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (177 / 100) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (4) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((2, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (729 / 100) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((3, 8), .pdd (203 / 25) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((3, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (63 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((4, 7), .pdd (143 / 10) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((4, 8), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (193 / 10) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 6), .pdd (114 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 7), .pdd (26) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 8), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (257 / 10) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 5), .pdd (162 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 6), .pdd (192 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 7), .pdd (219 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_i0_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w5_4 chain_13_G_i0_r6 = true := by
  decide +kernel

def chain_13_G_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 1 / 2,
  W_hi := 5 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 167 / 4000, 233 / 4000, 61 / 800],
        ds := [2559 / 10000000, 28239 / 10000000, 9729 / 2500000, 65993 / 10000000, 9683 / 1000000],
        B' := 10313 / 40,
        cert := { m := 515, r := 13 / 20, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (7 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (551 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (629 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (176 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (921 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (54 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (62 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (137 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (167 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (197 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (45 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_i0_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w5_4 chain_13_G_i0_r7 = true := by
  decide +kernel

def chain_13_G_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 1 / 2,
  W_hi := 5 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 167 / 4000, 233 / 4000],
        ds := [2559 / 10000000, 28239 / 10000000, 9729 / 2500000, 65993 / 10000000],
        B' := 6688 / 25,
        cert := { m := 535, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (313 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (173 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (541 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (619 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (347 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (901 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (53 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (61 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i0_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w5_4 chain_13_G_i0_r8 = true := by
  decide +kernel

def chain_13_G_i1_r3 : WIntervalChainRat := {
  r := 3,
  X := 67600 / 433,
  Dcell := 63,
  W_lo := 5 / 4,
  W_hi := 13 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 67619 / 200,
    cert := { m := 676, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 10605000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 23 / 1000, 3 / 80, 101 / 2000, 67 / 1000, 11 / 125, 2 / 21, 9 / 70],
        ds := [1207 / 10000000, 223 / 500000, 15489 / 10000000, 17323 / 5000000, 9239 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000, 149191 / 5000000],
        B' := 329,
        cert := { m := 658, r := 0, t := 1 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (153 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (359 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (459 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (531 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (181 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (621 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (929 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (941 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2615400000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 23 / 500, 13 / 200, 149 / 2000, 181 / 2000, 209 / 2000, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000, 28049 / 1250000],
        B' := 64051 / 200,
        cert := { m := 640, r := 51 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (171 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (401 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (123 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (269 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (693 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (109 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (169 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (117 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (149 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (477 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (88 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 681130000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 200, 69 / 2000, 101 / 2000, 67 / 1000, 181 / 2000, 97 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7791 / 10000000, 16743 / 5000000, 44649 / 10000000, 14883 / 2500000, 79377 / 10000000, 105837 / 10000000, 35279 / 2500000, 37631 / 2000000],
        B' := 31569 / 100,
        cert := { m := 631, r := 19 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (53 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (263 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (373 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (423 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (129 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (303 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (153 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (789 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (167 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (187 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (237 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (15) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (21) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (96 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 337440000000000000000000,
      nextRow := {
        Rs := [1 / 182, 37 / 2000, 3 / 80, 27 / 500, 71 / 1000, 181 / 2000, 57 / 500, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 12481 / 10000000, 16623 / 5000000, 5541 / 1250000, 1847 / 312500, 39403 / 5000000, 4203 / 400000, 140101 / 10000000, 93401 / 5000000],
        B' := 62591 / 200,
        cert := { m := 625, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (43 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (147 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (169 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (389 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (121 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (287 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (659 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (136 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (361 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (224 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (53 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (238 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (139 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (37 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 221550000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 57 / 1000, 299 / 4000, 181 / 2000, 93 / 800, 63 / 500, 273 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 37443 / 10000000, 1997 / 400000, 66567 / 10000000, 22189 / 2500000, 59171 / 5000000, 15779 / 1000000, 210387 / 10000000],
        B' := 7661 / 25,
        cert := { m := 612, r := 22 / 25, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (257 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (6) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (34 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (301 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (773 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (939 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (11) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (23 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (161 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (103 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (293 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (222 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 81336000000000000000000,
      nextRow := {
        Rs := [1 / 182, 43 / 2000, 83 / 2000, 57 / 1000, 299 / 4000, 377 / 4000, 93 / 800, 261 / 2000, 43 / 250],
        ds := [1207 / 10000000, 27 / 15625, 47767 / 10000000, 6369 / 1000000, 85041 / 10000000, 28347 / 2500000, 9449 / 625000, 201579 / 10000000, 502099 / 10000000],
        B' := 7256 / 25,
        cert := { m := 580, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (267 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (177 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (99 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (87 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (13) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (161 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (96 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (221 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 3), .pdd (147 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (369 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (229 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (303 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (379 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 6729100000000000000000,
      nextRow := {
        Rs := [19 / 2000, 111 / 4000, 83 / 2000, 57 / 1000, 299 / 4000, 377 / 4000, 93 / 800, 567 / 4000, 43 / 250],
        ds := [3609 / 10000000, 27189 / 10000000, 38083 / 10000000, 61063 / 10000000, 93533 / 10000000, 65903 / 5000000, 185221 / 10000000, 263133 / 10000000, 379599 / 10000000],
        B' := 27909 / 100,
        cert := { m := 558, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (199 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (183 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((8, 3), .pdd (155) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (121) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (113) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1210500000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 83 / 2000, 57 / 1000, 299 / 4000, 377 / 4000, 93 / 800, 567 / 4000, 43 / 250],
        ds := [783 / 1000000, 287 / 125000, 119 / 31250, 3053 / 500000, 9353 / 1000000, 659 / 50000, 9261 / 500000, 26313 / 1000000, 37959 / 1000000],
        B' := 55031 / 200,
        cert := { m := 550, r := 31 / 100, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (87 / 50) { m := 558, r := 0, t := 1 } 280 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i1_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w13_8 chain_13_G_i1_r3 = true := by
  decide +kernel

def chain_13_G_i1_r4 : WIntervalChainRat := {
  r := 4,
  X := 71182800 / 20417,
  Dcell := 1053,
  W_lo := 5 / 4,
  W_hi := 13 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 16773 / 50,
    cert := { m := 670, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 53 / 2000, 3 / 80, 101 / 2000, 67 / 1000, 181 / 2000, 2 / 21],
        ds := [1207 / 10000000, 223 / 500000, 867 / 400000, 289 / 100000, 9151 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000],
        B' := 65083 / 200,
        cert := { m := 650, r := 83 / 100, t := 6 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (61 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (98 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (267 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (28 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (791 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (981 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (11 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (937 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1128200000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 99 / 2000, 67 / 1000, 2 / 25, 181 / 2000, 223 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 22851 / 5000000, 7617 / 1250000, 81249 / 10000000, 27083 / 2500000, 169663 / 10000000],
        B' := 62401 / 200,
        cert := { m := 624, r := 1 / 100, t := 2 }
      },
      closures := [
        ((2, 11), .pdd (121 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (33 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (103 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (107 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (207 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (141 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (749 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (541 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (819 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (951 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 143340000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 57 / 1000, 299 / 4000, 181 / 2000, 93 / 800, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 60021 / 10000000, 20007 / 2500000, 21341 / 2000000, 71137 / 5000000, 189699 / 10000000],
        B' := 11803 / 40,
        cert := { m := 590, r := 3 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (61 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (84 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (409 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (409 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (499 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (609 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (739 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (577 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (747 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (911 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (111 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (107 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (69 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (109 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (77 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (199 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (109 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (307 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 10596000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 83 / 2000, 57 / 1000, 299 / 4000, 377 / 4000, 93 / 800, 567 / 4000],
        ds := [2559 / 10000000, 28239 / 10000000, 38083 / 10000000, 61063 / 10000000, 93533 / 10000000, 65903 / 5000000, 185221 / 10000000, 263133 / 10000000],
        B' := 56001 / 200,
        cert := { m := 560, r := 1 / 100, t := 2 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (351 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (289 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (317 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (71 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (153 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (321 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (341 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (361 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 3), .pdd (367 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (69) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (723 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1042900000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 83 / 2000, 57 / 1000, 299 / 4000, 377 / 4000, 93 / 800, 567 / 4000],
        ds := [783 / 1000000, 287 / 125000, 119 / 31250, 3053 / 500000, 9353 / 1000000, 659 / 50000, 9261 / 500000, 26313 / 1000000],
        B' := 6852 / 25,
        cert := { m := 548, r := 4 / 25, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (49 / 25) { m := 560, r := 0, t := 1 } 281 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i1_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w13_8 chain_13_G_i1_r4 = true := by
  decide +kernel

def chain_13_G_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 5 / 4,
  W_hi := 13 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 65419 / 200,
    cert := { m := 654, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 6 / 125, 8 / 125, 9 / 125, 181 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 21403 / 5000000, 2283 / 400000, 761 / 100000, 120237 / 10000000],
        B' := 12187 / 40,
        cert := { m := 609, r := 7 / 20, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (241 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (31 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (139 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (193 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (117 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (202 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (2701 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (881 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (133 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (89 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (29 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 34463000000000000000000,
      nextRow := {
        Rs := [3 / 500, 111 / 4000, 83 / 2000, 57 / 1000, 299 / 4000, 377 / 4000, 93 / 800],
        ds := [1439 / 10000000, 3613 / 1250000, 38539 / 10000000, 61063 / 10000000, 93533 / 10000000, 65903 / 5000000, 185221 / 10000000],
        B' := 6961 / 25,
        cert := { m := 556, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (53 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (93 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (447 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (26 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (149 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (749 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (899 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (217 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (109 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (137 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (82 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (58 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (147 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (37 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (116 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (91 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (231 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (291 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 608890000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 83 / 2000, 57 / 1000, 299 / 4000, 377 / 4000, 93 / 800],
        ds := [783 / 1000000, 287 / 125000, 119 / 31250, 3053 / 500000, 9353 / 1000000, 659 / 50000, 9261 / 500000],
        B' := 53801 / 200,
        cert := { m := 538, r := 1 / 100, t := 2 }
      },
      closures := [
        ((1, 10), .pdd (37 / 20) { m := 556, r := 0, t := 1 } 279 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i1_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w13_8 chain_13_G_i1_r5 = true := by
  decide +kernel

def chain_13_G_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 5 / 4,
  W_hi := 13 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 7 / 125, 137 / 2000, 181 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 2253 / 400000, 75101 / 10000000, 69953 / 5000000],
        B' := 5541 / 20,
        cert := { m := 554, r := 1 / 10, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (253 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (88 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (213 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (193 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (259 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (653 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (79 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (401 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (54 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (68 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (867 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (127 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (171 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 362100000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 83 / 2000, 57 / 1000, 299 / 4000, 377 / 4000],
        ds := [783 / 1000000, 287 / 125000, 119 / 31250, 3053 / 500000, 9353 / 1000000, 659 / 50000],
        B' := 26083 / 100,
        cert := { m := 521, r := 33 / 50, t := 6 }
      },
      closures := [
        ((1, 10), .pdd (177 / 100) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (4) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((2, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (367 / 50) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((3, 8), .pdd (817 / 100) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((3, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (129 / 10) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((4, 7), .pdd (74 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((4, 8), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (199 / 10) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 6), .pdd (118 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 7), .pdd (27) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 8), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (269 / 10) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 5), .pdd (339 / 10) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 6), .pdd (201 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 7), .pdd (229 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_i1_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w13_8 chain_13_G_i1_r6 = true := by
  decide +kernel

def chain_13_G_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 5 / 4,
  W_hi := 13 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 83 / 2000, 57 / 1000, 299 / 4000],
        ds := [2559 / 10000000, 28239 / 10000000, 38083 / 10000000, 61063 / 10000000, 93533 / 10000000],
        B' := 51739 / 200,
        cert := { m := 517, r := 39 / 100, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (7 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (277 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (633 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (709 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (949 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (127 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (71 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (173 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (102 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (233 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_i1_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w13_8 chain_13_G_i1_r7 = true := by
  decide +kernel

def chain_13_G_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 5 / 4,
  W_hi := 13 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 83 / 2000, 57 / 1000],
        ds := [2559 / 10000000, 28239 / 10000000, 38083 / 10000000, 61063 / 10000000],
        B' := 53633 / 200,
        cert := { m := 536, r := 33 / 100, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (313 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (173 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (136 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (623 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (699 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (929 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (11) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (25 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i1_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w13_8 chain_13_G_i1_r8 = true := by
  decide +kernel

def chain_13_G_i2_r3 : WIntervalChainRat := {
  r := 3,
  X := 4258800 / 32453,
  Dcell := 63,
  W_lo := 13 / 8,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 33697 / 100,
    cert := { m := 673, r := 47 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 10605000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 23 / 1000, 3 / 80, 101 / 2000, 67 / 1000, 11 / 125, 2 / 21, 9 / 70],
        ds := [1207 / 10000000, 223 / 500000, 15489 / 10000000, 17323 / 5000000, 9239 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000, 149191 / 5000000],
        B' := 32787 / 100,
        cert := { m := 655, r := 37 / 50, t := 6 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (153 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (359 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (459 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (531 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (181 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (621 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (929 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (941 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2615400000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 23 / 500, 13 / 200, 149 / 2000, 181 / 2000, 209 / 2000, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000, 28049 / 1250000],
        B' := 2553 / 8,
        cert := { m := 638, r := 1 / 4, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (171 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (401 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (123 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (269 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (693 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (109 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (169 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (117 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (149 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (477 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (88 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 681130000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 200, 69 / 2000, 101 / 2000, 67 / 1000, 181 / 2000, 97 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7791 / 10000000, 16743 / 5000000, 44649 / 10000000, 14883 / 2500000, 79377 / 10000000, 105837 / 10000000, 35279 / 2500000, 37631 / 2000000],
        B' := 7864 / 25,
        cert := { m := 629, r := 3 / 25, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (53 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (263 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (373 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (423 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (129 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (303 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (153 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (789 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (167 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (187 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (237 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (15) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (21) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (96 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 337440000000000000000000,
      nextRow := {
        Rs := [1 / 182, 37 / 2000, 3 / 80, 27 / 500, 71 / 1000, 181 / 2000, 57 / 500, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 12481 / 10000000, 16623 / 5000000, 5541 / 1250000, 1847 / 312500, 39403 / 5000000, 4203 / 400000, 140101 / 10000000, 93401 / 5000000],
        B' := 12473 / 40,
        cert := { m := 623, r := 13 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (43 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (147 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (169 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (389 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (121 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (287 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (659 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (136 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (361 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (224 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (53 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (238 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (139 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (37 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 221550000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 227 / 4000, 37 / 500, 181 / 2000, 461 / 4000, 63 / 500, 273 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 37443 / 10000000, 1997 / 400000, 66567 / 10000000, 22189 / 2500000, 59171 / 5000000, 15779 / 1000000, 210387 / 10000000],
        B' := 30531 / 100,
        cert := { m := 610, r := 31 / 50, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (213 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (517 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (603 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (171 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (153 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (787 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (239 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (111 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (59 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (82 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (211 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (293 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (222 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 81336000000000000000000,
      nextRow := {
        Rs := [1 / 182, 43 / 2000, 33 / 800, 227 / 4000, 37 / 500, 187 / 2000, 461 / 4000, 261 / 2000, 341 / 2000],
        ds := [1207 / 10000000, 27 / 15625, 591 / 125000, 197 / 31250, 2663 / 312500, 56811 / 5000000, 18937 / 1250000, 40399 / 2000000, 481551 / 10000000],
        B' := 57893 / 200,
        cert := { m := 578, r := 93 / 100, t := 6 }
      },
      closures := [
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (267 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (89 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (399 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (219 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (66 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (82 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (39 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (45 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 3), .pdd (147 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (369 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (229 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (311 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (39) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 7102800000000000000000,
      nextRow := {
        Rs := [19 / 2000, 111 / 4000, 33 / 800, 227 / 4000, 37 / 500, 187 / 2000, 461 / 4000, 281 / 2000, 341 / 2000],
        ds := [3609 / 10000000, 27189 / 10000000, 4657 / 1250000, 60753 / 10000000, 2819 / 312500, 32659 / 2500000, 90797 / 5000000, 258281 / 10000000, 186581 / 5000000],
        B' := 27879 / 100,
        cert := { m := 557, r := 29 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (197 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (361 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((8, 3), .pdd (152) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (120) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (113) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1375300000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 227 / 4000, 37 / 500, 187 / 2000, 461 / 4000, 281 / 2000, 341 / 2000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 243 / 40000, 451 / 50000, 13063 / 1000000, 18159 / 1000000, 6457 / 250000, 9329 / 250000],
        B' := 13743 / 50,
        cert := { m := 549, r := 18 / 25, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (41 / 25) { m := 557, r := 0, t := 1 } 279 0 0 1),
        ((1, 11), .pdd (177 / 100) { m := 557, r := 0, t := 1 } 279 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i2_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w29_16 chain_13_G_i2_r3 = true := by
  decide +kernel

def chain_13_G_i2_r4 : WIntervalChainRat := {
  r := 4,
  X := 71182800 / 20417,
  Dcell := 1053,
  W_lo := 13 / 8,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 16773 / 50,
    cert := { m := 670, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 53 / 2000, 3 / 80, 101 / 2000, 67 / 1000, 181 / 2000, 2 / 21],
        ds := [1207 / 10000000, 223 / 500000, 867 / 400000, 289 / 100000, 9151 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000],
        B' := 65083 / 200,
        cert := { m := 650, r := 83 / 100, t := 6 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (61 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (98 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (267 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (28 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (791 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (981 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (11 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (937 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1128200000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 99 / 2000, 67 / 1000, 2 / 25, 181 / 2000, 223 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 22851 / 5000000, 7617 / 1250000, 81249 / 10000000, 27083 / 2500000, 169663 / 10000000],
        B' := 62401 / 200,
        cert := { m := 624, r := 1 / 100, t := 2 }
      },
      closures := [
        ((2, 11), .pdd (121 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (33 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (103 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (107 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (207 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (141 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (749 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (541 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (819 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (951 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 143340000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 227 / 4000, 37 / 500, 181 / 2000, 461 / 4000, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 60021 / 10000000, 20007 / 2500000, 21341 / 2000000, 71137 / 5000000, 189699 / 10000000],
        B' := 11803 / 40,
        cert := { m := 590, r := 3 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (61 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (84 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (409 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (411 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (251 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (153 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (186 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (587 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (38 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (927 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (113 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (107 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (69 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (157 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (203 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (109 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (307 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 10596000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 227 / 4000, 37 / 500, 187 / 2000, 461 / 4000, 281 / 2000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 60753 / 10000000, 2819 / 312500, 32659 / 2500000, 90797 / 5000000, 258281 / 10000000],
        B' := 56147 / 200,
        cert := { m := 561, r := 47 / 100, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (351 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (291 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (319 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (357 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (156 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (163 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (173 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (367 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 3), .pdd (376 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (354 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (741 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1166600000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 227 / 4000, 37 / 500, 187 / 2000, 461 / 4000, 281 / 2000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 243 / 40000, 451 / 50000, 13063 / 1000000, 18159 / 1000000, 6457 / 250000],
        B' := 1374 / 5,
        cert := { m := 549, r := 3 / 5, t := 6 }
      },
      closures := [
        ((1, 10), .pdd (207 / 100) { m := 561, r := 0, t := 1 } 281 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i2_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w29_16 chain_13_G_i2_r4 = true := by
  decide +kernel

def chain_13_G_i2_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 13 / 8,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 65419 / 200,
    cert := { m := 654, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 6 / 125, 8 / 125, 9 / 125, 181 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 21403 / 5000000, 2283 / 400000, 761 / 100000, 120237 / 10000000],
        B' := 12187 / 40,
        cert := { m := 609, r := 7 / 20, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (241 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (31 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (139 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (193 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (117 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (202 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (2701 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (881 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (133 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (89 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (29 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 34463000000000000000000,
      nextRow := {
        Rs := [3 / 500, 111 / 4000, 33 / 800, 227 / 4000, 37 / 500, 187 / 2000, 461 / 4000],
        ds := [1439 / 10000000, 28549 / 10000000, 19033 / 5000000, 60753 / 10000000, 2819 / 312500, 32659 / 2500000, 90797 / 5000000],
        B' := 55811 / 200,
        cert := { m := 558, r := 11 / 100, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (53 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (15 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (9 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (523 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (6) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (753 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (181 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (883 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (111 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (139 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (167 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (59 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (15) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (94 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (118 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (93 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (118 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (297 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 669370000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 227 / 4000, 37 / 500, 187 / 2000, 461 / 4000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 243 / 40000, 451 / 50000, 13063 / 1000000, 18159 / 1000000],
        B' := 53921 / 200,
        cert := { m := 539, r := 21 / 100, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (193 / 100) { m := 558, r := 0, t := 1 } 280 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i2_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w29_16 chain_13_G_i2_r5 = true := by
  decide +kernel

def chain_13_G_i2_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 13 / 8,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 7 / 125, 137 / 2000, 181 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 2253 / 400000, 75101 / 10000000, 69953 / 5000000],
        B' := 5541 / 20,
        cert := { m := 554, r := 1 / 10, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (253 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (88 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (213 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (193 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (259 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (653 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (79 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (401 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (54 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (68 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (867 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (127 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (171 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 362100000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 227 / 4000, 37 / 500, 187 / 2000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 243 / 40000, 451 / 50000, 13063 / 1000000],
        B' := 2613 / 10,
        cert := { m := 522, r := 3 / 5, t := 6 }
      },
      closures := [
        ((1, 10), .pdd (177 / 100) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (4) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((2, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (739 / 100) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((3, 8), .pdd (411 / 50) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((3, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (13) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((4, 7), .pdd (149 / 10) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((4, 8), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (203 / 10) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 6), .pdd (241 / 10) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 7), .pdd (137 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 8), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (273 / 10) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 5), .pdd (172 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 6), .pdd (204 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 7), .pdd (233 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_i2_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w29_16 chain_13_G_i2_r6 = true := by
  decide +kernel

def chain_13_G_i2_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 13 / 8,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 227 / 4000, 37 / 500],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 60753 / 10000000, 2819 / 312500],
        B' := 51823 / 200,
        cert := { m := 518, r := 23 / 100, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (7 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (279 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (637 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (713 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (191 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (64 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (72 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (88 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (207 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (237 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_i2_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w29_16 chain_13_G_i2_r7 = true := by
  decide +kernel

def chain_13_G_i2_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 13 / 8,
  W_hi := 29 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 227 / 4000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 60753 / 10000000],
        B' := 5367 / 20,
        cert := { m := 536, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (313 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (173 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (137 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (627 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (703 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (187 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (11) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (63 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i2_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w29_16 chain_13_G_i2_r8 = true := by
  decide +kernel

def chain_13_G_i3_r3 : WIntervalChainRat := {
  r := 3,
  X := 9360 / 83,
  Dcell := 63,
  W_lo := 29 / 16,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 67197 / 200,
    cert := { m := 671, r := 97 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 10605000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 23 / 1000, 3 / 80, 101 / 2000, 67 / 1000, 11 / 125, 2 / 21, 9 / 70],
        ds := [1207 / 10000000, 223 / 500000, 15489 / 10000000, 17323 / 5000000, 9239 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000, 149191 / 5000000],
        B' := 65377 / 200,
        cert := { m := 653, r := 77 / 100, t := 6 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (153 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (359 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (459 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (531 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (181 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (621 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (929 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (941 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2615400000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 23 / 500, 13 / 200, 149 / 2000, 181 / 2000, 209 / 2000, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000, 28049 / 1250000],
        B' := 15907 / 50,
        cert := { m := 636, r := 7 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (171 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (401 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (123 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (269 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (693 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (109 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (169 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (117 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (149 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (477 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (88 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 681130000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 200, 69 / 2000, 101 / 2000, 67 / 1000, 181 / 2000, 97 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7791 / 10000000, 16743 / 5000000, 44649 / 10000000, 14883 / 2500000, 79377 / 10000000, 105837 / 10000000, 35279 / 2500000, 37631 / 2000000],
        B' := 12543 / 40,
        cert := { m := 627, r := 3 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (53 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (263 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (373 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (423 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (129 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (303 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (153 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (789 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (167 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (187 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (237 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (15) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (21) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (96 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 337440000000000000000000,
      nextRow := {
        Rs := [1 / 182, 37 / 2000, 3 / 80, 27 / 500, 71 / 1000, 181 / 2000, 57 / 500, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 12481 / 10000000, 16623 / 5000000, 5541 / 1250000, 1847 / 312500, 39403 / 5000000, 4203 / 400000, 140101 / 10000000, 93401 / 5000000],
        B' := 7771 / 25,
        cert := { m := 621, r := 17 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (43 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (147 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (169 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (389 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (121 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (287 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (659 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (136 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (361 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (224 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (53 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (238 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (139 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (37 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 221550000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 9 / 160, 147 / 2000, 181 / 2000, 457 / 4000, 63 / 500, 273 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 37443 / 10000000, 1997 / 400000, 66567 / 10000000, 22189 / 2500000, 59171 / 5000000, 15779 / 1000000, 210387 / 10000000],
        B' := 12173 / 40,
        cert := { m := 608, r := 13 / 20, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (431 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (131 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (611 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (173 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (31 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (797 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (967 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (113 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (12) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (167 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (43 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (293 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (222 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 81336000000000000000000,
      nextRow := {
        Rs := [1 / 182, 43 / 2000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 261 / 2000, 169 / 1000],
        ds := [1207 / 10000000, 27 / 15625, 46311 / 10000000, 61749 / 10000000, 17113 / 2000000, 114087 / 10000000, 38029 / 2500000, 101411 / 5000000, 461183 / 10000000],
        B' := 7223 / 25,
        cert := { m := 577, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (267 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (89 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (399 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (219 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (67 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (167 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (199 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (229 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 3), .pdd (147 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (369 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (229 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (32) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (401 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 7604700000000000000000,
      nextRow := {
        Rs := [9 / 1000, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 557 / 4000, 169 / 1000],
        ds := [3239 / 10000000, 27559 / 10000000, 4657 / 1250000, 29247 / 5000000, 44759 / 5000000, 127999 / 10000000, 89001 / 5000000, 126737 / 5000000, 18339 / 500000],
        B' := 55843 / 200,
        cert := { m := 558, r := 43 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (99 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (71 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((8, 3), .pdd (148) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (118) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (112) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1708000000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 557 / 4000, 169 / 1000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 5849 / 1000000, 8951 / 1000000, 12799 / 1000000, 89 / 5000, 25347 / 1000000, 18339 / 500000],
        B' := 54933 / 200,
        cert := { m := 549, r := 33 / 100, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (163 / 100) { m := 558, r := 0, t := 1 } 280 1 7 10),
        ((1, 11), .pdd (44 / 25) { m := 558, r := 0, t := 1 } 280 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i3_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w2_1 chain_13_G_i3_r3 = true := by
  decide +kernel

def chain_13_G_i3_r4 : WIntervalChainRat := {
  r := 4,
  X := 4448925 / 1351,
  Dcell := 1053,
  W_lo := 29 / 16,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 33509 / 100,
    cert := { m := 670, r := 9 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 53 / 2000, 3 / 80, 101 / 2000, 67 / 1000, 181 / 2000, 2 / 21],
        ds := [1207 / 10000000, 223 / 500000, 867 / 400000, 289 / 100000, 9151 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000],
        B' := 65009 / 200,
        cert := { m := 650, r := 9 / 100, t := 2 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (61 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (98 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (267 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (28 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (791 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (981 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (11 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (937 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1128200000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 99 / 2000, 67 / 1000, 2 / 25, 181 / 2000, 223 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 22851 / 5000000, 7617 / 1250000, 81249 / 10000000, 27083 / 2500000, 169663 / 10000000],
        B' := 62327 / 200,
        cert := { m := 623, r := 27 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (121 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (33 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (103 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (107 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (207 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (141 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (749 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (541 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (819 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (951 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 143340000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 9 / 160, 147 / 2000, 181 / 2000, 457 / 4000, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 60021 / 10000000, 20007 / 2500000, 21341 / 2000000, 71137 / 5000000, 189699 / 10000000],
        B' := 58941 / 200,
        cert := { m := 589, r := 41 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (61 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (84 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (409 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (417 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (127 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (31 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (753 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (297 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (769 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (469 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (57 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (107 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (69 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (57 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (161 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (104 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (109 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (307 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 10596000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 557 / 4000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 29247 / 5000000, 44759 / 5000000, 127999 / 10000000, 89001 / 5000000, 126737 / 5000000],
        B' := 56209 / 200,
        cert := { m := 562, r := 9 / 100, t := 2 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (351 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (291 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (319 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (357 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (317 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (166 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (176 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (373 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 3), .pdd (771 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (363 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (76) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1295400000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000, 557 / 4000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 5849 / 1000000, 8951 / 1000000, 12799 / 1000000, 89 / 5000, 25347 / 1000000],
        B' := 27511 / 100,
        cert := { m := 550, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (209 / 100) { m := 562, r := 0, t := 1 } 282 1 9 10),
        ((1, 11), .pdd (11 / 5) { m := 562, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i3_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w2_1 chain_13_G_i3_r4 = true := by
  decide +kernel

def chain_13_G_i3_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 29 / 16,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 65419 / 200,
    cert := { m := 654, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 6 / 125, 8 / 125, 9 / 125, 181 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 21403 / 5000000, 2283 / 400000, 761 / 100000, 120237 / 10000000],
        B' := 12187 / 40,
        cert := { m := 609, r := 7 / 20, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (241 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (31 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (139 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (193 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (117 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (202 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (2701 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (881 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (133 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (89 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (29 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 34463000000000000000000,
      nextRow := {
        Rs := [3 / 500, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000],
        ds := [1439 / 10000000, 28549 / 10000000, 19033 / 5000000, 29247 / 5000000, 44759 / 5000000, 127999 / 10000000, 89001 / 5000000],
        B' := 55923 / 200,
        cert := { m := 559, r := 23 / 100, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (53 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (15 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (9 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (523 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (152 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (763 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (229 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (447 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (141 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (12) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (76 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (191 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (24) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (19) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (121 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (303 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 729440000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000, 457 / 4000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 5849 / 1000000, 8951 / 1000000, 12799 / 1000000, 89 / 5000],
        B' := 6754 / 25,
        cert := { m := 540, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (201 / 100) { m := 559, r := 0, t := 1 } 280 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i3_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w2_1 chain_13_G_i3_r5 = true := by
  decide +kernel

def chain_13_G_i3_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 29 / 16,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 7 / 125, 137 / 2000, 181 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 2253 / 400000, 75101 / 10000000, 69953 / 5000000],
        B' := 5541 / 20,
        cert := { m := 554, r := 1 / 10, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (253 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (88 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (213 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (193 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (259 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (653 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (79 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (401 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (54 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (68 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (867 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (127 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (171 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 362100000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000, 371 / 4000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 5849 / 1000000, 8951 / 1000000, 12799 / 1000000],
        B' := 26173 / 100,
        cert := { m := 523, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (177 / 100) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (4) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((2, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (739 / 100) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((3, 8), .pdd (411 / 50) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((3, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (66 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((4, 7), .pdd (15) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((4, 8), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (41 / 2) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 6), .pdd (243 / 10) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 7), .pdd (139 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 8), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (139 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 5), .pdd (35) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 6), .pdd (83 / 2) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 7), .pdd (237 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_i3_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w2_1 chain_13_G_i3_r6 = true := by
  decide +kernel

def chain_13_G_i3_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 29 / 16,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 9 / 160, 147 / 2000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 29247 / 5000000, 44759 / 5000000],
        B' := 25941 / 100,
        cert := { m := 518, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (7 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (279 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (637 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (713 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (967 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (57 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (13) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (73 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (179 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (21) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (24) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_i3_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w2_1 chain_13_G_i3_r7 = true := by
  decide +kernel

def chain_13_G_i3_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 29 / 16,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 9 / 160],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 29247 / 5000000],
        B' := 53719 / 200,
        cert := { m := 537, r := 19 / 100, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (313 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (173 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (137 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (627 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (703 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (473 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (64 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i3_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w2_1 chain_13_G_i3_r8 = true := by
  decide +kernel

def chain_13_G_i4_r3 : WIntervalChainRat := {
  r := 3,
  X := 2129400 / 22193,
  Dcell := 63,
  W_lo := 2,
  W_hi := 35 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 66987 / 200,
    cert := { m := 669, r := 87 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 10605000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 23 / 1000, 3 / 80, 101 / 2000, 67 / 1000, 11 / 125, 2 / 21, 9 / 70],
        ds := [1207 / 10000000, 223 / 500000, 15489 / 10000000, 17323 / 5000000, 9239 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000, 149191 / 5000000],
        B' := 65167 / 200,
        cert := { m := 651, r := 67 / 100, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (153 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (359 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (459 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (531 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (181 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (621 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (929 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (941 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2615400000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 23 / 500, 13 / 200, 149 / 2000, 181 / 2000, 209 / 2000, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000, 28049 / 1250000],
        B' := 31709 / 100,
        cert := { m := 634, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (171 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (401 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (123 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (269 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (693 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (109 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (169 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (117 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (149 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (477 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (88 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 681130000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 200, 69 / 2000, 101 / 2000, 67 / 1000, 181 / 2000, 97 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7791 / 10000000, 16743 / 5000000, 44649 / 10000000, 14883 / 2500000, 79377 / 10000000, 105837 / 10000000, 35279 / 2500000, 37631 / 2000000],
        B' := 12501 / 40,
        cert := { m := 625, r := 1 / 20, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (53 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (263 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (373 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (423 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (129 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (303 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (153 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (789 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (167 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (187 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (237 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (15) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (21) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (96 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 337440000000000000000000,
      nextRow := {
        Rs := [1 / 182, 37 / 2000, 3 / 80, 27 / 500, 71 / 1000, 181 / 2000, 227 / 2000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 12481 / 10000000, 16623 / 5000000, 5541 / 1250000, 1847 / 312500, 39403 / 5000000, 4203 / 400000, 140101 / 10000000, 93401 / 5000000],
        B' := 30979 / 100,
        cert := { m := 619, r := 29 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (43 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (147 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (169 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (389 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (121 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (287 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (659 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (136 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (361 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (224 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (53 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (481 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (141 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (187 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 221550000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 223 / 4000, 73 / 1000, 181 / 2000, 227 / 2000, 63 / 500, 273 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 37443 / 10000000, 1997 / 400000, 66567 / 10000000, 22189 / 2500000, 59171 / 5000000, 15779 / 1000000, 210387 / 10000000],
        B' := 12131 / 40,
        cert := { m := 606, r := 11 / 20, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (437 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (53 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (619 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (701 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (627 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (403 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (979 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (57 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (293 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (222 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 81336000000000000000000,
      nextRow := {
        Rs := [1 / 182, 43 / 2000, 33 / 800, 223 / 4000, 73 / 1000, 23 / 250, 227 / 2000, 261 / 2000, 671 / 4000],
        ds := [1207 / 10000000, 27 / 15625, 45351 / 10000000, 60469 / 10000000, 8591 / 1000000, 114547 / 10000000, 15273 / 1000000, 203641 / 10000000, 111087 / 2500000],
        B' := 7207 / 25,
        cert := { m := 576, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (267 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (89 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (399 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (219 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (137 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (17) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (101 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (116 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 3), .pdd (147 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (369 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (229 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (164 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (41) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 8099000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 111 / 4000, 33 / 800, 223 / 4000, 73 / 1000, 23 / 250, 227 / 2000, 553 / 4000, 671 / 4000],
        ds := [2889 / 10000000, 27909 / 10000000, 4657 / 1250000, 28127 / 5000000, 22207 / 2500000, 125387 / 10000000, 22089 / 1250000, 249207 / 10000000, 361043 / 10000000],
        B' := 11181 / 40,
        cert := { m := 559, r := 1 / 20, t := 2 }
      },
      closures := [
        ((1, 11), .pdd (2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (349 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (189 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((8, 3), .pdd (144) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (117) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (111) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2105300000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 223 / 4000, 73 / 1000, 23 / 250, 227 / 2000, 553 / 4000, 671 / 4000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 9 / 1600, 4441 / 500000, 6269 / 500000, 17671 / 1000000, 623 / 25000, 4513 / 125000],
        B' := 54863 / 200,
        cert := { m := 548, r := 63 / 100, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (161 / 100) { m := 559, r := 1 / 25, t := 2 } 280 8 593 10000),
        ((1, 11), .pdd (87 / 50) { m := 559, r := 0, t := 1 } 280 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i4_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w35_16 chain_13_G_i4_r3 = true := by
  decide +kernel

def chain_13_G_i4_r4 : WIntervalChainRat := {
  r := 4,
  X := 7909200 / 2681,
  Dcell := 1053,
  W_lo := 2,
  W_hi := 35 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 2675 / 8,
    cert := { m := 668, r := 3 / 4, t := 4 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 53 / 2000, 3 / 80, 101 / 2000, 67 / 1000, 181 / 2000, 2 / 21],
        ds := [1207 / 10000000, 223 / 500000, 867 / 400000, 289 / 100000, 9151 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000],
        B' := 32433 / 100,
        cert := { m := 648, r := 33 / 50, t := 6 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (61 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (98 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (267 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (28 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (791 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (981 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (11 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (937 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1128200000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 99 / 2000, 67 / 1000, 2 / 25, 181 / 2000, 223 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 22851 / 5000000, 7617 / 1250000, 81249 / 10000000, 27083 / 2500000, 169663 / 10000000],
        B' := 7773 / 25,
        cert := { m := 621, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (121 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (33 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (103 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (107 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (207 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (141 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (749 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (541 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (819 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (951 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 143340000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 223 / 4000, 73 / 1000, 181 / 2000, 227 / 2000, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 60021 / 10000000, 20007 / 2500000, 21341 / 2000000, 71137 / 5000000, 189699 / 10000000],
        B' := 29399 / 100,
        cert := { m := 587, r := 49 / 50, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (61 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (84 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (409 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (211 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (103 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (157 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (763 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (601 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (389 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (19 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (58 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (107 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (69 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (58 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (163 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (211 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (109 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (307 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 10596000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 223 / 4000, 73 / 1000, 23 / 250, 227 / 2000, 553 / 4000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 28127 / 5000000, 22207 / 2500000, 125387 / 10000000, 22089 / 1250000, 249207 / 10000000],
        B' := 11237 / 40,
        cert := { m := 561, r := 17 / 20, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (351 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (291 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (319 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (357 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (161 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (337 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (179 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (38) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 3), .pdd (787 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (741 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (155 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1419700000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 223 / 4000, 73 / 1000, 23 / 250, 227 / 2000, 553 / 4000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 9 / 1600, 4441 / 500000, 6269 / 500000, 17671 / 1000000, 623 / 25000],
        B' := 54999 / 200,
        cert := { m := 549, r := 99 / 100, t := 6 }
      },
      closures := [
        ((1, 10), .pdd (101 / 50) { m := 561, r := 0, t := 1 } 281 0 0 1),
        ((1, 11), .pdd (107 / 50) { m := 561, r := 0, t := 1 } 281 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i4_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w35_16 chain_13_G_i4_r4 = true := by
  decide +kernel

def chain_13_G_i4_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7583,
  Dcell := 13609,
  W_lo := 2,
  W_hi := 35 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 65419 / 200,
    cert := { m := 654, r := 19 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 6 / 125, 8 / 125, 9 / 125, 181 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 21403 / 5000000, 2283 / 400000, 761 / 100000, 120237 / 10000000],
        B' := 12187 / 40,
        cert := { m := 609, r := 7 / 20, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (241 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (31 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (139 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (193 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (117 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (202 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (2701 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (881 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (133 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (89 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (29 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 34463000000000000000000,
      nextRow := {
        Rs := [3 / 500, 111 / 4000, 33 / 800, 223 / 4000, 73 / 1000, 23 / 250, 227 / 2000],
        ds := [1439 / 10000000, 28549 / 10000000, 19033 / 5000000, 28127 / 5000000, 22207 / 2500000, 125387 / 10000000, 22089 / 1250000],
        B' := 2801 / 10,
        cert := { m := 560, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (53 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (15 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (9 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (523 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (123 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (193 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (927 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (226 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (57 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (143 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (171 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (61 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (31 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (39 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (122 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (193 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (49 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (154 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 785990000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 223 / 4000, 73 / 1000, 23 / 250, 227 / 2000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 9 / 1600, 4441 / 500000, 6269 / 500000, 17671 / 1000000],
        B' := 54129 / 200,
        cert := { m := 541, r := 29 / 100, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (209 / 100) { m := 560, r := 0, t := 1 } 281 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i4_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w35_16 chain_13_G_i4_r5 = true := by
  decide +kernel

def chain_13_G_i4_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 2,
  W_hi := 35 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 223 / 4000, 137 / 2000, 181 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 2253 / 400000, 75101 / 10000000, 69953 / 5000000],
        B' := 5541 / 20,
        cert := { m := 554, r := 1 / 10, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (253 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (88 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (213 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (389 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (521 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (657 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (159 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (401 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (54 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (68 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (867 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (127 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (171 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 362100000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 223 / 4000, 73 / 1000, 23 / 250],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 9 / 1600, 4441 / 500000, 6269 / 500000],
        B' := 26217 / 100,
        cert := { m := 524, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (177 / 100) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (4) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((2, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (739 / 100) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((3, 8), .pdd (411 / 50) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((3, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (104 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 6), .pdd (123 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 7), .pdd (281 / 10) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 8), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (283 / 10) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 5), .pdd (178 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 6), .pdd (211 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 7), .pdd (241 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_i4_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w35_16 chain_13_G_i4_r6 = true := by
  decide +kernel

def chain_13_G_i4_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 2,
  W_hi := 35 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 223 / 4000, 73 / 1000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 28127 / 5000000, 22207 / 2500000],
        B' := 51943 / 200,
        cert := { m := 519, r := 43 / 100, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (7 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (279 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (637 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (713 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (979 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (23 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (131 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (74 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (181 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (106 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (243 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_i4_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w35_16 chain_13_G_i4_r7 = true := by
  decide +kernel

def chain_13_G_i4_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 2,
  W_hi := 35 / 16,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 223 / 4000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 28127 / 5000000],
        B' := 5377 / 20,
        cert := { m := 537, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (313 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (173 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (137 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (627 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (703 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (479 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (113 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (129 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i4_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w35_16 chain_13_G_i4_r8 = true := by
  decide +kernel

def chain_13_G_i5_r3 : WIntervalChainRat := {
  r := 3,
  X := 4258800 / 51707,
  Dcell := 63,
  W_lo := 35 / 16,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 16697 / 50,
    cert := { m := 667, r := 22 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 10605000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 23 / 1000, 3 / 80, 101 / 2000, 67 / 1000, 11 / 125, 2 / 21, 9 / 70],
        ds := [1207 / 10000000, 223 / 500000, 15489 / 10000000, 17323 / 5000000, 9239 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000, 149191 / 5000000],
        B' := 8121 / 25,
        cert := { m := 649, r := 17 / 25, t := 6 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (153 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (359 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (459 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (531 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (181 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (621 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (929 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (941 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2615400000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 23 / 500, 13 / 200, 149 / 2000, 181 / 2000, 209 / 2000, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000, 28049 / 1250000],
        B' := 63219 / 200,
        cert := { m := 632, r := 19 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (171 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (401 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (123 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (269 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (693 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (109 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (169 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (117 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (149 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (477 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (88 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 681130000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 200, 69 / 2000, 101 / 2000, 67 / 1000, 181 / 2000, 97 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7791 / 10000000, 16743 / 5000000, 44649 / 10000000, 14883 / 2500000, 79377 / 10000000, 105837 / 10000000, 35279 / 2500000, 37631 / 2000000],
        B' := 31153 / 100,
        cert := { m := 623, r := 3 / 50, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (53 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (263 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (373 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (423 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (129 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (303 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (153 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (789 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (167 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (187 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (237 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (15) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (21) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (96 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 337440000000000000000000,
      nextRow := {
        Rs := [1 / 182, 37 / 2000, 3 / 80, 27 / 500, 71 / 1000, 181 / 2000, 9 / 80, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 12481 / 10000000, 16623 / 5000000, 5541 / 1250000, 1847 / 312500, 39403 / 5000000, 4203 / 400000, 140101 / 10000000, 93401 / 5000000],
        B' := 61759 / 200,
        cert := { m := 617, r := 59 / 100, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (43 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (147 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (169 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (389 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (121 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (287 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (659 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (136 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (361 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (224 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (53 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (983 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (72 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (191 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 221550000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 29 / 400, 181 / 2000, 9 / 80, 63 / 500, 273 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 37443 / 10000000, 1997 / 400000, 66567 / 10000000, 22189 / 2500000, 59171 / 5000000, 15779 / 1000000, 210387 / 10000000],
        B' := 60457 / 200,
        cert := { m := 604, r := 57 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (22 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (267 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (623 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (141 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (127 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (204 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (991 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (58 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (293 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (222 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 81336000000000000000000,
      nextRow := {
        Rs := [1 / 182, 43 / 2000, 33 / 800, 111 / 2000, 29 / 400, 73 / 800, 9 / 80, 261 / 2000, 333 / 2000],
        ds := [1207 / 10000000, 27 / 15625, 359 / 80000, 29917 / 5000000, 43041 / 5000000, 114777 / 10000000, 38259 / 2500000, 12753 / 625000, 427637 / 10000000],
        B' := 2301 / 8,
        cert := { m := 575, r := 1 / 4, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (267 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (89 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (399 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (219 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (139 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (173 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (103 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (237 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 3), .pdd (147 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (369 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (229 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (67 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (42) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 8526500000000000000000,
      nextRow := {
        Rs := [17 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 29 / 400, 73 / 800, 9 / 80, 549 / 4000, 333 / 2000],
        ds := [2889 / 10000000, 27909 / 10000000, 4657 / 1250000, 55141 / 10000000, 87031 / 10000000, 307 / 25000, 17317 / 1000000, 247227 / 10000000, 355351 / 10000000],
        B' := 55843 / 200,
        cert := { m := 558, r := 43 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (197 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (69 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (373 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((8, 3), .pdd (141) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (115) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (111) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2339300000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 29 / 400, 73 / 800, 9 / 80, 549 / 4000, 333 / 2000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 8703 / 1000000, 307 / 25000, 17317 / 1000000, 12361 / 500000, 7107 / 200000],
        B' := 10973 / 40,
        cert := { m := 548, r := 13 / 20, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (167 / 100) { m := 558, r := 0, t := 1 } 280 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i5_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w19_8 chain_13_G_i5_r3 = true := by
  decide +kernel

def chain_13_G_i5_r4 : WIntervalChainRat := {
  r := 4,
  X := 71182800 / 26693,
  Dcell := 1053,
  W_lo := 35 / 16,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 66743 / 200,
    cert := { m := 667, r := 43 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 53 / 2000, 3 / 80, 101 / 2000, 67 / 1000, 181 / 2000, 2 / 21],
        ds := [1207 / 10000000, 223 / 500000, 867 / 400000, 289 / 100000, 9151 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000],
        B' := 12947 / 40,
        cert := { m := 647, r := 7 / 20, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (61 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (98 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (267 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (28 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (791 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (981 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (11 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (937 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1128200000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 99 / 2000, 67 / 1000, 2 / 25, 181 / 2000, 223 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 22851 / 5000000, 7617 / 1250000, 81249 / 10000000, 27083 / 2500000, 169663 / 10000000],
        B' := 62053 / 200,
        cert := { m := 620, r := 53 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (121 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (33 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (103 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (107 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (207 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (141 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (749 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (541 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (819 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (951 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 143340000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 29 / 400, 181 / 2000, 9 / 80, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 60021 / 10000000, 20007 / 2500000, 21341 / 2000000, 71137 / 5000000, 189699 / 10000000],
        B' := 58667 / 200,
        cert := { m := 586, r := 67 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (61 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (84 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (409 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (259 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (158 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (192 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (609 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (197 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (961 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (117 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (107 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (69 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (59 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (167 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (108 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (109 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (307 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 10596000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 29 / 400, 73 / 800, 9 / 80, 549 / 4000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 87031 / 10000000, 307 / 25000, 17317 / 1000000, 247227 / 10000000],
        B' := 5617 / 20,
        cert := { m := 561, r := 7 / 10, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (351 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (291 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (319 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (357 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (164 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (343 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (73 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (193 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 3), .pdd (803 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (378 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (791 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1552600000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 111 / 2000, 29 / 400, 73 / 800, 9 / 80, 549 / 4000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 2757 / 500000, 8703 / 1000000, 307 / 25000, 17317 / 1000000, 12361 / 500000],
        B' := 54983 / 200,
        cert := { m := 549, r := 83 / 100, t := 6 }
      },
      closures := [
        ((1, 10), .pdd (49 / 25) { m := 561, r := 0, t := 1 } 281 0 0 1),
        ((1, 11), .pdd (52 / 25) { m := 561, r := 0, t := 1 } 281 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i5_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w19_8 chain_13_G_i5_r4 = true := by
  decide +kernel

def chain_13_G_i5_r5 : WIntervalChainRat := {
  r := 5,
  X := 459984200 / 7881,
  Dcell := 13609,
  W_lo := 35 / 16,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 65369 / 200,
    cert := { m := 653, r := 69 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 6 / 125, 8 / 125, 9 / 125, 181 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 21403 / 5000000, 2283 / 400000, 761 / 100000, 120237 / 10000000],
        B' := 12177 / 40,
        cert := { m := 608, r := 17 / 20, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (241 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (31 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (139 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (193 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (117 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (202 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (2701 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (881 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (133 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (89 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (29 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 34463000000000000000000,
      nextRow := {
        Rs := [3 / 500, 111 / 4000, 33 / 800, 111 / 2000, 29 / 400, 73 / 800, 9 / 80],
        ds := [1439 / 10000000, 28549 / 10000000, 19033 / 5000000, 55141 / 10000000, 87031 / 10000000, 307 / 25000, 17317 / 1000000],
        B' := 14019 / 50,
        cert := { m := 560, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (53 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (15 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (9 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (523 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (619 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (777 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (933 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (183 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (23 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (72 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (173 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 4), .pdd (62 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (79 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (99 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (249 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (197 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (251 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (63 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 852750000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 111 / 2000, 29 / 400, 73 / 800, 9 / 80],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 2757 / 500000, 8703 / 1000000, 307 / 25000, 17317 / 1000000],
        B' := 10837 / 40,
        cert := { m := 541, r := 17 / 20, t := 6 }
      },
      closures := [
        ((1, 10), .pdd (211 / 100) { m := 560, r := 0, t := 1 } 281 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i5_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w19_8 chain_13_G_i5_r5 = true := by
  decide +kernel

def chain_13_G_i5_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 35 / 16,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 137 / 2000, 181 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 2253 / 400000, 75101 / 10000000, 69953 / 5000000],
        B' := 5541 / 20,
        cert := { m := 554, r := 1 / 10, t := 2 }
      },
      closures := [
        ((2, 10), .pdd (253 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (88 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (213 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (21 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (331 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (8) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (401 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (54 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (68 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (867 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (127 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (171 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 362100000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 111 / 2000, 29 / 400, 73 / 800],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 2757 / 500000, 8703 / 1000000, 307 / 25000],
        B' := 52513 / 200,
        cert := { m := 525, r := 13 / 100, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (177 / 100) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (4) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((2, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (739 / 100) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((3, 8), .pdd (411 / 50) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((3, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (21) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 6), .pdd (249 / 10) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 7), .pdd (142 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 8), .dmax { m := 551, r := 0, t := 1 }),
        ((6, 4), .pdd (144 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 5), .pdd (181 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 6), .pdd (43) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((6, 7), .pdd (49) { m := 554, r := 0, t := 1 } 278 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_i5_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w19_8 chain_13_G_i5_r6 = true := by
  decide +kernel

def chain_13_G_i5_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 35 / 16,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 29 / 400],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 87031 / 10000000],
        B' := 10399 / 40,
        cert := { m := 519, r := 19 / 20, t := 8 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (7 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (279 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (637 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (713 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (493 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (58 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (66 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (15) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (183 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (43 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (49 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    }
  ]
}

theorem chain_13_G_i5_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w19_8 chain_13_G_i5_r7 = true := by
  decide +kernel

def chain_13_G_i5_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 35 / 16,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000],
        B' := 13449 / 50,
        cert := { m := 537, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (313 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (173 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (137 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (627 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (703 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (57 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (13) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i5_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w19_8 chain_13_G_i5_r8 = true := by
  decide +kernel

def chain_13_G_i6_r3 : WIntervalChainRat := {
  r := 3,
  X := 851760 / 11959,
  Dcell := 63,
  W_lo := 19 / 8,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 66599 / 200,
    cert := { m := 665, r := 99 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 10605000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 23 / 1000, 3 / 80, 101 / 2000, 67 / 1000, 11 / 125, 2 / 21, 9 / 70],
        ds := [1207 / 10000000, 223 / 500000, 15489 / 10000000, 17323 / 5000000, 9239 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000, 149191 / 5000000],
        B' := 64779 / 200,
        cert := { m := 647, r := 79 / 100, t := 6 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (153 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (359 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (459 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (531 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (181 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (621 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (929 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (941 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2615400000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 23 / 500, 13 / 200, 149 / 2000, 181 / 2000, 209 / 2000, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000, 28049 / 1250000],
        B' := 6303 / 20,
        cert := { m := 630, r := 3 / 10, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (171 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (401 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (123 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (269 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (693 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (109 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (169 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (117 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (149 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (477 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (88 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 681130000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 200, 69 / 2000, 101 / 2000, 67 / 1000, 361 / 4000, 97 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7791 / 10000000, 16743 / 5000000, 44649 / 10000000, 14883 / 2500000, 79377 / 10000000, 105837 / 10000000, 35279 / 2500000, 37631 / 2000000],
        B' := 62117 / 200,
        cert := { m := 621, r := 17 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (53 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (263 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (373 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (423 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (129 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (303 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (153 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (789 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (168 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (47 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (237 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (15) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (21) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (96 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 337440000000000000000000,
      nextRow := {
        Rs := [1 / 182, 37 / 2000, 3 / 80, 27 / 500, 71 / 1000, 361 / 4000, 89 / 800, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 12481 / 10000000, 16623 / 5000000, 5541 / 1250000, 1847 / 312500, 39403 / 5000000, 4203 / 400000, 140101 / 10000000, 93401 / 5000000],
        B' := 6157 / 20,
        cert := { m := 615, r := 7 / 10, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (43 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (147 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (169 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (389 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (121 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (287 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (659 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (136 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (361 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (224 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (53 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (101 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (74 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (98 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 221550000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 143 / 2000, 361 / 4000, 89 / 800, 63 / 500, 273 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 37443 / 10000000, 1997 / 400000, 66567 / 10000000, 22189 / 2500000, 59171 / 5000000, 15779 / 1000000, 210387 / 10000000],
        B' := 15067 / 50,
        cert := { m := 602, r := 17 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (22 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (267 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (623 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (141 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (13 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (209 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (101 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (59 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (293 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (222 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 81336000000000000000000,
      nextRow := {
        Rs := [1 / 182, 43 / 2000, 33 / 800, 111 / 2000, 143 / 2000, 361 / 4000, 89 / 800, 261 / 2000, 329 / 2000],
        ds := [1207 / 10000000, 27 / 15625, 359 / 80000, 29917 / 5000000, 81271 / 10000000, 115947 / 10000000, 38649 / 2500000, 12883 / 625000, 401159 / 10000000],
        B' := 28727 / 100,
        cert := { m := 574, r := 27 / 50, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (267 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (89 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (399 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (219 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((8, 3), .pdd (147 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (369 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (229 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (174 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (437 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 9338800000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 143 / 2000, 361 / 4000, 89 / 800, 271 / 2000, 329 / 2000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 81271 / 10000000, 1213 / 100000, 169243 / 10000000, 239323 / 10000000, 69593 / 2000000],
        B' := 56003 / 200,
        cert := { m := 560, r := 3 / 100, t := 2 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (337 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (183 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((8, 3), .pdd (137) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (114) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (110) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 3059000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 143 / 2000, 361 / 4000, 89 / 800, 271 / 2000, 329 / 2000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 8127 / 1000000, 1213 / 100000, 4231 / 250000, 5983 / 250000, 8699 / 250000],
        B' := 1372 / 5,
        cert := { m := 548, r := 4 / 5, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (171 / 100) { m := 560, r := 0, t := 1 } 281 1 9 10),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i6_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w11_4 chain_13_G_i6_r3 = true := by
  decide +kernel

def chain_13_G_i6_r4 : WIntervalChainRat := {
  r := 4,
  X := 35591400 / 14971,
  Dcell := 1053,
  W_lo := 19 / 8,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 33297 / 100,
    cert := { m := 665, r := 47 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 53 / 2000, 3 / 80, 101 / 2000, 67 / 1000, 181 / 2000, 2 / 21],
        ds := [1207 / 10000000, 223 / 500000, 867 / 400000, 289 / 100000, 9151 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000],
        B' := 32293 / 100,
        cert := { m := 645, r := 43 / 50, t := 6 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (61 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (98 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (267 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (28 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (791 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (981 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (11 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (937 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1128200000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 99 / 2000, 67 / 1000, 2 / 25, 181 / 2000, 223 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 22851 / 5000000, 7617 / 1250000, 81249 / 10000000, 27083 / 2500000, 169663 / 10000000],
        B' := 61903 / 200,
        cert := { m := 619, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 11), .pdd (121 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (33 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (103 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (107 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (207 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (141 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (749 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (541 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (819 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (951 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 143340000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 143 / 2000, 361 / 4000, 89 / 800, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 60021 / 10000000, 20007 / 2500000, 21341 / 2000000, 71137 / 5000000, 189699 / 10000000],
        B' := 58517 / 200,
        cert := { m := 585, r := 17 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (61 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (84 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (409 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (259 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (158 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (192 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (623 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (807 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (197 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (12) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (107 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (139 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (17) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (61 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (171 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (111 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (109 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (307 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 10596000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 143 / 2000, 361 / 4000, 89 / 800, 271 / 2000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 81271 / 10000000, 1213 / 100000, 169243 / 10000000, 239323 / 10000000],
        B' := 28099 / 100,
        cert := { m := 561, r := 49 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (351 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (291 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (319 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (357 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((8, 3), .pdd (416 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (783 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (82) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1779100000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 111 / 2000, 143 / 2000, 361 / 4000, 89 / 800, 271 / 2000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 2757 / 500000, 8127 / 1000000, 1213 / 100000, 4231 / 250000, 5983 / 250000],
        B' := 55011 / 200,
        cert := { m := 550, r := 11 / 100, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (193 / 100) { m := 561, r := 9 / 10, t := 2 } 281 0 0 1),
        ((1, 11), .pdd (41 / 20) { m := 561, r := 0, t := 1 } 281 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i6_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w11_4 chain_13_G_i6_r4 = true := by
  decide +kernel

def chain_13_G_i6_r5 : WIntervalChainRat := {
  r := 5,
  X := 14838200 / 279,
  Dcell := 13609,
  W_lo := 19 / 8,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 8156 / 25,
    cert := { m := 652, r := 12 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 6 / 125, 8 / 125, 9 / 125, 181 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 21403 / 5000000, 2283 / 400000, 761 / 100000, 120237 / 10000000],
        B' := 15191 / 50,
        cert := { m := 607, r := 16 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (241 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (31 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (139 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (193 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (117 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (202 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (2701 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (881 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (133 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (89 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (29 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 34463000000000000000000,
      nextRow := {
        Rs := [3 / 500, 111 / 4000, 33 / 800, 111 / 2000, 143 / 2000, 361 / 4000, 89 / 800],
        ds := [1439 / 10000000, 28549 / 10000000, 19033 / 5000000, 55141 / 10000000, 81271 / 10000000, 1213 / 100000, 169243 / 10000000],
        B' := 5609 / 20,
        cert := { m := 560, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (53 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (15 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (9 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (523 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (619 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (777 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (933 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (469 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (59 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (74 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (177 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (161 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (203 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (51 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (203 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (129 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (162 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 945930000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 111 / 2000, 143 / 2000, 361 / 4000, 89 / 800],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 2757 / 500000, 8127 / 1000000, 1213 / 100000, 4231 / 250000],
        B' := 54199 / 200,
        cert := { m := 541, r := 99 / 100, t := 6 }
      },
      closures := [
        ((1, 10), .pdd (52 / 25) { m := 560, r := 0, t := 1 } 281 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i6_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w11_4 chain_13_G_i6_r5 = true := by
  decide +kernel

def chain_13_G_i6_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 19 / 8,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 137 / 2000, 361 / 4000],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 2253 / 400000, 75101 / 10000000, 69049 / 5000000],
        B' := 55427 / 200,
        cert := { m := 554, r := 27 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (253 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (88 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (213 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (21 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (331 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (8) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (401 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (54 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (68 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (218 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (64 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (86 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 366840000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 111 / 2000, 143 / 2000, 361 / 4000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 2757 / 500000, 8127 / 1000000, 1213 / 100000],
        B' := 26309 / 100,
        cert := { m := 526, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (89 / 50) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (403 / 100) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((2, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (149 / 20) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((3, 8), .pdd (207 / 25) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((3, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (109 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 6), .pdd (129 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 7), .pdd (147 / 5) { m := 554, r := 0, t := 1 } 278 0 0 1),
        ((5, 8), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i6_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w11_4 chain_13_G_i6_r6 = true := by
  decide +kernel

def chain_13_G_i6_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 19 / 8,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 143 / 2000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 81271 / 10000000],
        B' := 13021 / 50,
        cert := { m := 520, r := 21 / 25, t := 8 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (7 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (279 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (637 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (713 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (493 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (58 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (66 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (153 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (187 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (22) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i6_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w11_4 chain_13_G_i6_r7 = true := by
  decide +kernel

def chain_13_G_i6_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 19 / 8,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000],
        B' := 13449 / 50,
        cert := { m := 537, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (313 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (173 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (137 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (627 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (703 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (57 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (13) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i6_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w11_4 chain_13_G_i6_r8 = true := by
  decide +kernel

def chain_13_G_i7_r3 : WIntervalChainRat := {
  r := 3,
  X := 85176 / 1571,
  Dcell := 63,
  W_lo := 11 / 4,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 13249 / 40,
    cert := { m := 662, r := 9 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 10605000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 23 / 1000, 3 / 80, 101 / 2000, 67 / 1000, 11 / 125, 2 / 21, 9 / 70],
        ds := [1207 / 10000000, 223 / 500000, 15489 / 10000000, 17323 / 5000000, 9239 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000, 149191 / 5000000],
        B' := 2577 / 8,
        cert := { m := 644, r := 1 / 4, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (153 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (359 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (459 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (531 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (181 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (621 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (929 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (941 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2615400000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 23 / 500, 13 / 200, 149 / 2000, 181 / 2000, 209 / 2000, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000, 28049 / 1250000],
        B' := 15669 / 50,
        cert := { m := 626, r := 19 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (171 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (401 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (123 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (269 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (693 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (109 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (169 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (117 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (149 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (477 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (88 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 681130000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 200, 69 / 2000, 101 / 2000, 67 / 1000, 353 / 4000, 97 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7791 / 10000000, 16743 / 5000000, 44649 / 10000000, 14883 / 2500000, 79377 / 10000000, 105837 / 10000000, 35279 / 2500000, 37631 / 2000000],
        B' := 61763 / 200,
        cert := { m := 617, r := 63 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (53 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (263 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (373 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (423 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (129 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (303 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (153 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (789 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (176 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (493 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (127 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (237 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (15) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (21) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (96 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 337440000000000000000000,
      nextRow := {
        Rs := [1 / 182, 37 / 2000, 3 / 80, 27 / 500, 283 / 4000, 353 / 4000, 109 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 12481 / 10000000, 16623 / 5000000, 5541 / 1250000, 1847 / 312500, 39403 / 5000000, 4203 / 400000, 140101 / 10000000, 93401 / 5000000],
        B' := 7652 / 25,
        cert := { m := 612, r := 4 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (43 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (147 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (169 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (389 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (121 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (287 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (659 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (547 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (363 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (451 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (107 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (53 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (31 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (103 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 221550000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 353 / 4000, 109 / 1000, 63 / 500, 273 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 37443 / 10000000, 1997 / 400000, 66567 / 10000000, 22189 / 2500000, 59171 / 5000000, 15779 / 1000000, 210387 / 10000000],
        B' := 59913 / 200,
        cert := { m := 599, r := 13 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (22 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (267 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (623 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (141 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (293 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (222 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 81336000000000000000000,
      nextRow := {
        Rs := [1 / 182, 43 / 2000, 33 / 800, 111 / 2000, 283 / 4000, 353 / 4000, 109 / 1000, 261 / 2000, 323 / 2000],
        ds := [1207 / 10000000, 27 / 15625, 221 / 50000, 29467 / 5000000, 78579 / 10000000, 13911 / 1250000, 158421 / 10000000, 52807 / 2500000, 362043 / 10000000],
        B' := 28653 / 100,
        cert := { m := 573, r := 3 / 50, t := 2 }
      },
      closures := [
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (267 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (89 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (399 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (219 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((8, 3), .pdd (147 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (369 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (229 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (369 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (463 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 10946000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 353 / 4000, 109 / 1000, 531 / 4000, 323 / 2000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000, 13911 / 1250000, 163701 / 10000000, 229639 / 10000000, 338353 / 10000000],
        B' := 13991 / 50,
        cert := { m := 559, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (81 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (353 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((8, 3), .pdd (128) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (110) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (109) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 3899200000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 353 / 4000, 109 / 1000, 531 / 4000, 323 / 2000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1391 / 125000, 1637 / 100000, 22963 / 1000000, 6767 / 200000],
        B' := 54841 / 200,
        cert := { m := 548, r := 41 / 100, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (8 / 5) { m := 559, r := 3 / 5, t := 2 } 280 1 1 10),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i7_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w7_2 chain_13_G_i7_r3 = true := by
  decide +kernel

def chain_13_G_i7_r4 : WIntervalChainRat := {
  r := 4,
  X := 35591400 / 19667,
  Dcell := 1053,
  W_lo := 11 / 4,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 66239 / 200,
    cert := { m := 662, r := 39 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 53 / 2000, 3 / 80, 101 / 2000, 67 / 1000, 181 / 2000, 2 / 21],
        ds := [1207 / 10000000, 223 / 500000, 867 / 400000, 289 / 100000, 9151 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000],
        B' := 64231 / 200,
        cert := { m := 642, r := 31 / 100, t := 4 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (61 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (98 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (267 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (28 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (791 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (981 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (11 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (937 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1128200000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 99 / 2000, 67 / 1000, 2 / 25, 181 / 2000, 223 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 22851 / 5000000, 7617 / 1250000, 81249 / 10000000, 27083 / 2500000, 169663 / 10000000],
        B' := 61549 / 200,
        cert := { m := 615, r := 49 / 100, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (121 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (33 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (103 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (107 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (207 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (141 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (749 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (541 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (819 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (951 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 143340000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 353 / 4000, 109 / 1000, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 60021 / 10000000, 20007 / 2500000, 21341 / 2000000, 71137 / 5000000, 189699 / 10000000],
        B' := 58163 / 200,
        cert := { m := 581, r := 63 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (61 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (84 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (409 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (259 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (158 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (192 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (127 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (411 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (61 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (113 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (73 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (89 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (64 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (18) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (233 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (109 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (307 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 10596000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 353 / 4000, 109 / 1000, 531 / 4000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000, 13911 / 1250000, 163701 / 10000000, 229639 / 10000000],
        B' := 28061 / 100,
        cert := { m := 561, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (351 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (291 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (319 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (357 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((8, 3), .pdd (441 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (83) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (434 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2205100000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 353 / 4000, 109 / 1000, 531 / 4000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1391 / 125000, 1637 / 100000, 22963 / 1000000],
        B' := 275,
        cert := { m := 550, r := 0, t := 1 }
      },
      closures := [
        ((1, 11), .pdd (48 / 25) { m := 561, r := 0, t := 1 } 281 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i7_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w7_2 chain_13_G_i7_r4 = true := by
  decide +kernel

def chain_13_G_i7_r5 : WIntervalChainRat := {
  r := 5,
  X := 57498025 / 1231,
  Dcell := 13609,
  W_lo := 11 / 4,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 65079 / 200,
    cert := { m := 650, r := 79 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 6 / 125, 8 / 125, 9 / 125, 181 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 21403 / 5000000, 2283 / 400000, 761 / 100000, 120237 / 10000000],
        B' := 12119 / 40,
        cert := { m := 605, r := 19 / 20, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (241 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (31 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (139 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (193 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (117 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (202 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (2701 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (881 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (133 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (89 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (29 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 34463000000000000000000,
      nextRow := {
        Rs := [3 / 500, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 353 / 4000, 109 / 1000],
        ds := [1439 / 10000000, 28549 / 10000000, 19033 / 5000000, 55141 / 10000000, 19251 / 2500000, 13911 / 1250000, 163701 / 10000000],
        B' := 28073 / 100,
        cert := { m := 561, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (53 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (15 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (9 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (523 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (619 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (777 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (933 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (191 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (12) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (151 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (181 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (106 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (267 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (213 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (271 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (34) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1125000000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 353 / 4000, 109 / 1000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 2757 / 500000, 77 / 10000, 1391 / 125000, 1637 / 100000],
        B' := 6782 / 25,
        cert := { m := 542, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (103 / 50) { m := 561, r := 0, t := 1 } 281 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i7_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w7_2 chain_13_G_i7_r5 = true := by
  decide +kernel

def chain_13_G_i7_r6 : WIntervalChainRat := {
  r := 6,
  X := 867274200 / 931,
  Dcell := 153954,
  W_lo := 11 / 4,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15709 / 50,
    cert := { m := 628, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 137 / 2000, 353 / 4000],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 2253 / 400000, 75101 / 10000000, 6191 / 500000],
        B' := 6946 / 25,
        cert := { m := 555, r := 17 / 25, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (253 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (88 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (213 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (21 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (331 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (8) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (401 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (54 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (68 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (457 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (67 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (18) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 409140000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 353 / 4000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 2757 / 500000, 77 / 10000, 1391 / 125000],
        B' := 264,
        cert := { m := 528, r := 0, t := 1 }
      },
      closures := [
        ((1, 10), .pdd (187 / 100) { m := 555, r := 0, t := 1 } 278 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (427 / 100) { m := 555, r := 0, t := 1 } 278 0 0 1),
        ((2, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (201 / 25) { m := 555, r := 0, t := 1 } 278 0 0 1),
        ((3, 8), .pdd (221 / 25) { m := 555, r := 0, t := 1 } 278 0 0 1),
        ((3, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (249 / 10) { m := 555, r := 0, t := 1 } 278 0 0 1),
        ((5, 6), .pdd (144 / 5) { m := 555, r := 0, t := 1 } 278 0 0 1),
        ((5, 7), .pdd (323 / 10) { m := 555, r := 0, t := 1 } 278 0 0 1),
        ((5, 8), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i7_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w7_2 chain_13_G_i7_r6 = true := by
  decide +kernel

def chain_13_G_i7_r7 : WIntervalChainRat := {
  r := 7,
  X := 41653886300 / 2037,
  Dcell := 2464727,
  W_lo := 11 / 4,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 60009 / 200,
    cert := { m := 600, r := 9 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000],
        B' := 10431 / 40,
        cert := { m := 521, r := 11 / 20, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (7 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (279 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (637 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (713 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (493 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (58 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (66 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (78 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (191 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (112 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i7_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w7_2 chain_13_G_i7_r7 = true := by
  decide +kernel

def chain_13_G_i7_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 11 / 4,
  W_hi := 7 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000],
        B' := 13449 / 50,
        cert := { m := 537, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (313 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (173 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (137 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (627 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (703 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (57 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (13) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i7_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w7_2 chain_13_G_i7_r8 = true := by
  decide +kernel

def chain_13_G_i8_r3 : WIntervalChainRat := {
  r := 3,
  X := 851760 / 25733,
  Dcell := 63,
  W_lo := 7 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000, 149191 / 5000000],
    B' := 65603 / 200,
    cert := { m := 656, r := 3 / 100, t := 2 }
  },
  steps := [
    {
      lamPrev := 10605000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 23 / 1000, 3 / 80, 101 / 2000, 67 / 1000, 11 / 125, 2 / 21, 9 / 70],
        ds := [1207 / 10000000, 223 / 500000, 15489 / 10000000, 17323 / 5000000, 9239 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000, 149191 / 5000000],
        B' := 63783 / 200,
        cert := { m := 637, r := 83 / 100, t := 6 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (153 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (359 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (459 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (531 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (181 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (621 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (929 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (941 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2615400000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 23 / 500, 13 / 200, 149 / 2000, 181 / 2000, 209 / 2000, 9 / 70],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 8409 / 2000000, 56061 / 10000000, 18687 / 2500000, 19933 / 2000000, 132887 / 10000000, 28049 / 1250000],
        B' := 31017 / 100,
        cert := { m := 620, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (41 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (137 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (171 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (401 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (123 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (387 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (269 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (693 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (109 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (169 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (117 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (149 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (477 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (88 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 681130000000000000000000,
      nextRow := {
        Rs := [1 / 182, 3 / 200, 69 / 2000, 101 / 2000, 67 / 1000, 351 / 4000, 97 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 7791 / 10000000, 16743 / 5000000, 44649 / 10000000, 14883 / 2500000, 79377 / 10000000, 105837 / 10000000, 35279 / 2500000, 37631 / 2000000],
        B' := 61121 / 200,
        cert := { m := 611, r := 21 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (53 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (263 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (309 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (373 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (423 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (129 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (303 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (153 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (789 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (713 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (997 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (129 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (237 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (15) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (21) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (121 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (96 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 337440000000000000000000,
      nextRow := {
        Rs := [1 / 182, 37 / 2000, 3 / 80, 27 / 500, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 9 / 70],
        ds := [1207 / 10000000, 12481 / 10000000, 16623 / 5000000, 5541 / 1250000, 1847 / 312500, 39403 / 5000000, 4203 / 400000, 140101 / 10000000, 93401 / 5000000],
        B' := 30287 / 100,
        cert := { m := 605, r := 37 / 50, t := 6 }
      },
      closures := [
        ((2, 10), .pdd (43 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (147 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (169 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (389 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (121 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (287 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (659 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (547 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (363 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (451 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (107 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (111 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (81 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (108 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 221550000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500, 273 / 2000],
        ds := [1207 / 10000000, 1479 / 1000000, 37443 / 10000000, 1997 / 400000, 66567 / 10000000, 22189 / 2500000, 59171 / 5000000, 15779 / 1000000, 210387 / 10000000],
        B' := 7409 / 25,
        cert := { m := 592, r := 18 / 25, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (56 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (22 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (267 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (623 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (141 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (293 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (222 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 81336000000000000000000,
      nextRow := {
        Rs := [1 / 182, 43 / 2000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000],
        ds := [1207 / 10000000, 27 / 15625, 221 / 50000, 29467 / 5000000, 78579 / 10000000, 107769 / 10000000, 74971 / 5000000, 53207 / 2500000, 311981 / 10000000],
        B' := 56961 / 200,
        cert := { m := 569, r := 61 / 100, t := 4 }
      },
      closures := [
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (267 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (89 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (399 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (219 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((8, 3), .pdd (301 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (377 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (234 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 3), .pdd (203 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((9, 4), .pdd (254 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 13754000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000, 53207 / 2500000, 311981 / 10000000],
        B' := 55683 / 200,
        cert := { m := 556, r := 83 / 100, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (153 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (67 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 5144100000000000000000,
      nextRow := {
        Rs := [3 / 250, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000, 627 / 4000],
        ds := [23 / 40000, 2503 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000, 15599 / 500000],
        B' := 10957 / 40,
        cert := { m := 547, r := 17 / 20, t := 6 }
      },
      closures := [
        ((1, 11), .pdd (1373 / 1000) { m := 556, r := 4 / 5, t := 4 } 279 32 182 10000),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i8_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w13_2 chain_13_G_i8_r3 = true := by
  decide +kernel

def chain_13_G_i8_r4 : WIntervalChainRat := {
  r := 4,
  X := 71182800 / 64429,
  Dcell := 1053,
  W_lo := 7 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000, 79357 / 5000000],
    B' := 32799 / 100,
    cert := { m := 655, r := 49 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 5288600000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 84, 53 / 2000, 3 / 80, 101 / 2000, 67 / 1000, 181 / 2000, 2 / 21],
        ds := [1207 / 10000000, 223 / 500000, 867 / 400000, 289 / 100000, 9151 / 2000000, 63431 / 10000000, 3383 / 400000, 112767 / 10000000],
        B' := 63589 / 200,
        cert := { m := 635, r := 89 / 100, t := 6 }
      },
      closures := [
        ((3, 9), .pdd (59 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .pdd (61 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (98 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (267 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (28 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (791 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (661 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (981 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (11 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (937 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1128200000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 99 / 2000, 67 / 1000, 2 / 25, 181 / 2000, 223 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 22851 / 5000000, 7617 / 1250000, 81249 / 10000000, 27083 / 2500000, 169663 / 10000000],
        B' := 60907 / 200,
        cert := { m := 609, r := 7 / 100, t := 2 }
      },
      closures := [
        ((2, 11), .pdd (121 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (33 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (311 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (103 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (107 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (207 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (141 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (749 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (541 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (819 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (56 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (951 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (169 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 143340000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 63 / 500],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 60021 / 10000000, 20007 / 2500000, 21341 / 2000000, 71137 / 5000000, 189699 / 10000000],
        B' := 57521 / 200,
        cert := { m := 575, r := 21 / 100, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (61 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (84 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (409 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (106 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (259 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (158 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (192 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (127 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (411 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (61 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (57 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (147 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (18) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (67 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (189 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (122 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (109 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (307 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 10596000000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000, 53207 / 2500000],
        B' := 11147 / 40,
        cert := { m := 557, r := 7 / 20, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (351 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (291 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (319 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (357 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((8, 3), .pdd (189 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 4), .pdd (889 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((8, 5), .pdd (931 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 2682500000000000000000,
      nextRow := {
        Rs := [27 / 2000, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000, 259 / 2000],
        ds := [91 / 125000, 2351 / 1000000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000, 10641 / 500000],
        B' := 54613 / 200,
        cert := { m := 546, r := 13 / 100, t := 4 }
      },
      closures := [
        ((1, 11), .pdd (153 / 100) { m := 557, r := 0, t := 1 } 279 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i8_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w13_2 chain_13_G_i8_r4 = true := by
  decide +kernel

def chain_13_G_i8_r5 : WIntervalChainRat := {
  r := 5,
  X := 919968400 / 32263,
  Dcell := 13609,
  W_lo := 7 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000, 22319 / 2500000],
    B' := 32219 / 100,
    cert := { m := 644, r := 19 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 1084800000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 6 / 125, 8 / 125, 9 / 125, 181 / 2000],
        ds := [1207 / 10000000, 6081 / 10000000, 24067 / 10000000, 21403 / 5000000, 2283 / 400000, 761 / 100000, 120237 / 10000000],
        B' := 59953 / 200,
        cert := { m := 599, r := 53 / 100, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (241 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (329 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 7), .pdd (31 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (429 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (139 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (193 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (117 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (202 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (2701 / 500) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (881 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (133 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (89 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (29 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 34463000000000000000000,
      nextRow := {
        Rs := [3 / 500, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000],
        ds := [1439 / 10000000, 28549 / 10000000, 19033 / 5000000, 55141 / 10000000, 19251 / 2500000, 107769 / 10000000, 74971 / 5000000],
        B' := 55661 / 200,
        cert := { m := 556, r := 61 / 100, t := 4 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (233 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (53 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (15 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (9 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (523 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (619 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (777 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (933 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (191 / 20) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (12) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (151 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (181 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (171 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (43 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (27) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 4), .pdd (223 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 5), .pdd (142 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((7, 6), .pdd (178 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 1268400000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000, 107 / 1000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000, 7497 / 500000],
        B' := 5377 / 20,
        cert := { m := 537, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 10), .pdd (31 / 20) { m := 556, r := 0, t := 1 } 279 0 0 1),
        ((1, 11), .pdd (42 / 25) { m := 556, r := 0, t := 1 } 279 0 0 1),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i8_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w13_2 chain_13_G_i8_r5 = true := by
  decide +kernel

def chain_13_G_i8_r6 : WIntervalChainRat := {
  r := 6,
  X := 231273120 / 359,
  Dcell := 153954,
  W_lo := 7 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000, 25901 / 5000000],
    B' := 15589 / 50,
    cert := { m := 623, r := 14 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 109560000000000000000000,
      nextRow := {
        Rs := [1 / 182, 1 / 50, 3 / 80, 111 / 2000, 137 / 2000, 351 / 4000],
        ds := [1207 / 10000000, 1479 / 1000000, 8049 / 2000000, 2253 / 400000, 75101 / 10000000, 1203 / 100000],
        B' := 27563 / 100,
        cert := { m := 551, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 10), .pdd (253 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 8), .pdd (88 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (213 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (391 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (21 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (331 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .pdd (8) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 5), .pdd (273 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (401 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (54 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .pdd (68 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 5), .pdd (37 / 4) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 6), .pdd (68 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((6, 7), .pdd (91 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1)
      ]
    },
    {
      lamPrev := 421110000000000000000,
      nextRow := {
        Rs := [7 / 500, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000, 351 / 4000],
        ds := [783 / 1000000, 287 / 125000, 149 / 40000, 2757 / 500000, 77 / 10000, 1347 / 125000],
        B' := 52363 / 200,
        cert := { m := 523, r := 63 / 100, t := 4 }
      },
      closures := [
        ((1, 10), .pdd (147 / 100) { m := 551, r := 0, t := 1 } 276 0 0 1),
        ((1, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (13 / 4) { m := 551, r := 0, t := 1 } 276 0 0 1),
        ((2, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (281 / 50) { m := 551, r := 0, t := 1 } 276 0 0 1),
        ((3, 8), .pdd (649 / 100) { m := 551, r := 0, t := 1 } 276 0 0 1),
        ((3, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (147 / 10) { m := 551, r := 0, t := 1 } 276 0 0 1),
        ((5, 6), .pdd (94 / 5) { m := 551, r := 0, t := 1 } 276 0 0 1),
        ((5, 7), .pdd (113 / 5) { m := 551, r := 0, t := 1 } 276 0 0 1),
        ((5, 8), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i8_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w13_2 chain_13_G_i8_r6 = true := by
  decide +kernel

def chain_13_G_i8_r7 : WIntervalChainRat := {
  r := 7,
  X := 10413471575 / 516,
  Dcell := 2464727,
  W_lo := 7 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000, 7583 / 2500000],
    B' := 7499 / 25,
    cert := { m := 599, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 9086100000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000, 283 / 4000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000, 19251 / 2500000],
        B' := 52137 / 200,
        cert := { m := 521, r := 37 / 100, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (159 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (7 / 2) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (279 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (637 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (713 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (493 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (58 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (66 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 }),
        ((5, 5), .pdd (78 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 6), .pdd (191 / 10) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 7), .pdd (112 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((5, 8), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i8_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w13_2 chain_13_G_i8_r7 = true := by
  decide +kernel

def chain_13_G_i8_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 7 / 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [1207 / 10000000, 223 / 500000, 9509 / 10000000, 17471 / 10000000],
    B' := 1511 / 5,
    cert := { m := 604, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 9121300000000000000000,
      nextRow := {
        Rs := [1 / 125, 111 / 4000, 33 / 800, 111 / 2000],
        ds := [2559 / 10000000, 28069 / 10000000, 18713 / 5000000, 55141 / 10000000],
        B' := 13449 / 50,
        cert := { m := 537, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 551, r := 0, t := 1 }),
        ((2, 9), .pdd (313 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 10), .pdd (173 / 50) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((2, 11), .dmax { m := 551, r := 0, t := 1 }),
        ((3, 7), .pdd (137 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 8), .pdd (627 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 9), .pdd (703 / 100) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((3, 10), .dmax { m := 551, r := 0, t := 1 }),
        ((4, 6), .pdd (241 / 25) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 7), .pdd (57 / 5) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 8), .pdd (13) { m := 564, r := 0, t := 1 } 282 0 0 1),
        ((4, 9), .dmax { m := 551, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_13_G_i8_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 NQ_thirteen_W_G facsBase13
      B_tgt_thirteen_W_G (some B_mid5_thirteen_W_G) caps_13_w13_2 chain_13_G_i8_r8 = true := by
  decide +kernel

private def Wlo_13_G (iv : Fin 9) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | 1 => 5 / 4
  | 2 => 13 / 8
  | 3 => 29 / 16
  | 4 => 2
  | 5 => 35 / 16
  | 6 => 19 / 8
  | 7 => 11 / 4
  | _ => 7 / 2

private def Whi_13_G (iv : Fin 9) : ℚ :=
  match iv.1 with
  | 0 => 5 / 4
  | 1 => 13 / 8
  | 2 => 29 / 16
  | 3 => 2
  | 4 => 35 / 16
  | 5 => 19 / 8
  | 6 => 11 / 4
  | 7 => 7 / 2
  | _ => 13 / 2

private def capsOf_13_G (iv : Fin 9) : List ℚ :=
  match iv.1 with
  | 0 => caps_13_w5_4
  | 1 => caps_13_w13_8
  | 2 => caps_13_w29_16
  | 3 => caps_13_w2_1
  | 4 => caps_13_w35_16
  | 5 => caps_13_w19_8
  | 6 => caps_13_w11_4
  | 7 => caps_13_w7_2
  | _ => caps_13_w13_2

private def chainOf_13_G (iv : Fin 9) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | 0, 0 => chain_13_G_i0_r3
  | 0, 1 => chain_13_G_i0_r4
  | 0, 2 => chain_13_G_i0_r5
  | 0, 3 => chain_13_G_i0_r6
  | 0, 4 => chain_13_G_i0_r7
  | 0, _ => chain_13_G_i0_r8
  | 1, 0 => chain_13_G_i1_r3
  | 1, 1 => chain_13_G_i1_r4
  | 1, 2 => chain_13_G_i1_r5
  | 1, 3 => chain_13_G_i1_r6
  | 1, 4 => chain_13_G_i1_r7
  | 1, _ => chain_13_G_i1_r8
  | 2, 0 => chain_13_G_i2_r3
  | 2, 1 => chain_13_G_i2_r4
  | 2, 2 => chain_13_G_i2_r5
  | 2, 3 => chain_13_G_i2_r6
  | 2, 4 => chain_13_G_i2_r7
  | 2, _ => chain_13_G_i2_r8
  | 3, 0 => chain_13_G_i3_r3
  | 3, 1 => chain_13_G_i3_r4
  | 3, 2 => chain_13_G_i3_r5
  | 3, 3 => chain_13_G_i3_r6
  | 3, 4 => chain_13_G_i3_r7
  | 3, _ => chain_13_G_i3_r8
  | 4, 0 => chain_13_G_i4_r3
  | 4, 1 => chain_13_G_i4_r4
  | 4, 2 => chain_13_G_i4_r5
  | 4, 3 => chain_13_G_i4_r6
  | 4, 4 => chain_13_G_i4_r7
  | 4, _ => chain_13_G_i4_r8
  | 5, 0 => chain_13_G_i5_r3
  | 5, 1 => chain_13_G_i5_r4
  | 5, 2 => chain_13_G_i5_r5
  | 5, 3 => chain_13_G_i5_r6
  | 5, 4 => chain_13_G_i5_r7
  | 5, _ => chain_13_G_i5_r8
  | 6, 0 => chain_13_G_i6_r3
  | 6, 1 => chain_13_G_i6_r4
  | 6, 2 => chain_13_G_i6_r5
  | 6, 3 => chain_13_G_i6_r6
  | 6, 4 => chain_13_G_i6_r7
  | 6, _ => chain_13_G_i6_r8
  | 7, 0 => chain_13_G_i7_r3
  | 7, 1 => chain_13_G_i7_r4
  | 7, 2 => chain_13_G_i7_r5
  | 7, 3 => chain_13_G_i7_r6
  | 7, 4 => chain_13_G_i7_r7
  | 7, _ => chain_13_G_i7_r8
  | _, 0 => chain_13_G_i8_r3
  | _, 1 => chain_13_G_i8_r4
  | _, 2 => chain_13_G_i8_r5
  | _, 3 => chain_13_G_i8_r6
  | _, 4 => chain_13_G_i8_r7
  | _, _ => chain_13_G_i8_r8

private def ivList_13_G : List (Fin 9) := List.finRange 9

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` Endpoint for `n = 13` (`k = 14`):**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13` (Stage 1 `FastGenum` plugs in as a one-liner),
ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_thirteen_multirank_W_G_of_primeDivs
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 13 GenumCapsLow.genumCaps13)
    (hprime_divs : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_thirteen_W_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 13 ((1 : ℝ) / (13 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_thirteen_W_G primes_thirteen_W_G
    276 0 0 1 modulus_thirteen_W_G primes_thirteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_thirteen_W_G.toFinset, q) = NQ_thirteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans mod_thirteen_W_G_eq.symm)
  have hlog_ge : (B_tgt_thirteen_W_G : ℝ) ≤ Real.log ((360360 * NQ_thirteen_W_G : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v →
      360360 * NQ_thirteen_W_G ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_13_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 13) (M := 2048)
    (by omega) hprev
    (D := 360360) (N_Q := NQ_thirteen_W_G) (Q := primes_thirteen_W_G.toFinset) (facs := facsBase13)
    (tab := GcdShiftGen.dmaxTable 13) (Mn := StagedCellsLow.sharpM_13)
    (B_tgt := B_tgt_thirteen_W_G) (B_prior := (some B_mid5_thirteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_13_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_thirteen_W_G_m5 hprev hgenum hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_13_ok sharpM_13_bound_staged
    ivList_13_G Wlo_13_G Whi_13_G capsOf_13_G (fun _ => Fin 6) chainOf_13_G
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (5 / 4 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_13_G], by norm_num [Wlo_13_G]; linarith, by norm_num [Whi_13_G]; linarith⟩
    · push Not at h0
      by_cases h1 : w ≤ (13 / 8 : ℝ)
      · exact ⟨⟨1, by omega⟩, by simp [ivList_13_G], by norm_num [Wlo_13_G]; linarith, by norm_num [Whi_13_G]; linarith⟩
      · push Not at h1
        by_cases h2 : w ≤ (29 / 16 : ℝ)
        · exact ⟨⟨2, by omega⟩, by simp [ivList_13_G], by norm_num [Wlo_13_G]; linarith, by norm_num [Whi_13_G]; linarith⟩
        · push Not at h2
          by_cases h3 : w ≤ (2 : ℝ)
          · exact ⟨⟨3, by omega⟩, by simp [ivList_13_G], by norm_num [Wlo_13_G]; linarith, by norm_num [Whi_13_G]; linarith⟩
          · push Not at h3
            by_cases h4 : w ≤ (35 / 16 : ℝ)
            · exact ⟨⟨4, by omega⟩, by simp [ivList_13_G], by norm_num [Wlo_13_G]; linarith, by norm_num [Whi_13_G]; linarith⟩
            · push Not at h4
              by_cases h5 : w ≤ (19 / 8 : ℝ)
              · exact ⟨⟨5, by omega⟩, by simp [ivList_13_G], by norm_num [Wlo_13_G]; linarith, by norm_num [Whi_13_G]; linarith⟩
              · push Not at h5
                by_cases h6 : w ≤ (11 / 4 : ℝ)
                · exact ⟨⟨6, by omega⟩, by simp [ivList_13_G], by norm_num [Wlo_13_G]; linarith, by norm_num [Whi_13_G]; linarith⟩
                · push Not at h6
                  by_cases h7 : w ≤ (7 / 2 : ℝ)
                  · exact ⟨⟨7, by omega⟩, by simp [ivList_13_G], by norm_num [Wlo_13_G]; linarith, by norm_num [Whi_13_G]; linarith⟩
                  · push Not at h7
                    exact ⟨⟨8, by omega⟩, by simp [ivList_13_G], by norm_num [Wlo_13_G]; linarith, by norm_num [Whi_13_G]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk <;> interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
    have hpart := exists_dual_basis_genum_13 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · have hrow : effCapG_13 3 a ≤ 63 := effCapG_13_rowCap_3 a hra ha_le
        have hr_eq : (chainOf_13_G iv ⟨0, by omega⟩).r = 3 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_13_G iv ⟨0, by omega⟩).Dcell = 63 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 3),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 3) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 3) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_13 4 a ≤ 1053 := effCapG_13_rowCap_4 a hra ha_le
        have hr_eq : (chainOf_13_G iv ⟨1, by omega⟩).r = 4 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_13_G iv ⟨1, by omega⟩).Dcell = 1053 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 4),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 4) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 4) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_13 5 a ≤ 13609 := effCapG_13_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_13_G iv ⟨2, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_13_G iv ⟨2, by omega⟩).Dcell = 13609 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_13 6 a ≤ 153954 := effCapG_13_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_13_G iv ⟨3, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_13_G iv ⟨3, by omega⟩).Dcell = 153954 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_13 7 a ≤ 2464727 := effCapG_13_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_13_G iv ⟨4, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_13_G iv ⟨4, by omega⟩).Dcell = 2464727 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_13 8 a ≤ 815730721 := effCapG_13_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_13_G iv ⟨5, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_13_G iv ⟨5, by omega⟩).Dcell = 815730721 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_13_G iv ⟨5, by omega⟩).r = 8 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      have hDc_eq : (chainOf_13_G iv ⟨5, by omega⟩).Dcell = 815730721 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 8),
          ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 8) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_13_G ⟨0, hiv⟩ ⟨0, hck⟩ = chain_13_G_i0_r3 from rfl]; dsimp only [chain_13_G_i0_r3]
        exact MultiRankShapeCert.schurW (by omega) (27279 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r3 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨0, hiv⟩ ⟨1, hck⟩ = chain_13_G_i0_r4 from rfl]; dsimp only [chain_13_G_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (20417 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨0, hiv⟩ ⟨2, hck⟩ = chain_13_G_i0_r5 from rfl]; dsimp only [chain_13_G_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨0, hiv⟩ ⟨3, hck⟩ = chain_13_G_i0_r6 from rfl]; dsimp only [chain_13_G_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨0, hiv⟩ ⟨4, hck⟩ = chain_13_G_i0_r7 from rfl]; dsimp only [chain_13_G_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨0, hiv⟩ ⟨5, hck⟩ = chain_13_G_i0_r8 from rfl]; dsimp only [chain_13_G_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_G ⟨1, hiv⟩ ⟨0, hck⟩ = chain_13_G_i1_r3 from rfl]; dsimp only [chain_13_G_i1_r3]
        exact MultiRankShapeCert.schurW (by omega) (27279 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r3 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨1, hiv⟩ ⟨1, hck⟩ = chain_13_G_i1_r4 from rfl]; dsimp only [chain_13_G_i1_r4]
        exact MultiRankShapeCert.schurW (by omega) (20417 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨1, hiv⟩ ⟨2, hck⟩ = chain_13_G_i1_r5 from rfl]; dsimp only [chain_13_G_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨1, hiv⟩ ⟨3, hck⟩ = chain_13_G_i1_r6 from rfl]; dsimp only [chain_13_G_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨1, hiv⟩ ⟨4, hck⟩ = chain_13_G_i1_r7 from rfl]; dsimp only [chain_13_G_i1_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨1, hiv⟩ ⟨5, hck⟩ = chain_13_G_i1_r8 from rfl]; dsimp only [chain_13_G_i1_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_G ⟨2, hiv⟩ ⟨0, hck⟩ = chain_13_G_i2_r3 from rfl]; dsimp only [chain_13_G_i2_r3]
        exact MultiRankShapeCert.schurW (by omega) (32453 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_13_r3_w13_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨2, hiv⟩ ⟨1, hck⟩ = chain_13_G_i2_r4 from rfl]; dsimp only [chain_13_G_i2_r4]
        exact MultiRankShapeCert.schurW (by omega) (20417 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨2, hiv⟩ ⟨2, hck⟩ = chain_13_G_i2_r5 from rfl]; dsimp only [chain_13_G_i2_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨2, hiv⟩ ⟨3, hck⟩ = chain_13_G_i2_r6 from rfl]; dsimp only [chain_13_G_i2_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨2, hiv⟩ ⟨4, hck⟩ = chain_13_G_i2_r7 from rfl]; dsimp only [chain_13_G_i2_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨2, hiv⟩ ⟨5, hck⟩ = chain_13_G_i2_r8 from rfl]; dsimp only [chain_13_G_i2_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_G ⟨3, hiv⟩ ⟨0, hck⟩ = chain_13_G_i3_r3 from rfl]; dsimp only [chain_13_G_i3_r3]
        exact MultiRankShapeCert.directW (by omega) (7553 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r3_w29_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨3, hiv⟩ ⟨1, hck⟩ = chain_13_G_i3_r4 from rfl]; dsimp only [chain_13_G_i3_r4]
        exact MultiRankShapeCert.schurW (by omega) (5404 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_13_r4_w29_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨3, hiv⟩ ⟨2, hck⟩ = chain_13_G_i3_r5 from rfl]; dsimp only [chain_13_G_i3_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨3, hiv⟩ ⟨3, hck⟩ = chain_13_G_i3_r6 from rfl]; dsimp only [chain_13_G_i3_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨3, hiv⟩ ⟨4, hck⟩ = chain_13_G_i3_r7 from rfl]; dsimp only [chain_13_G_i3_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨3, hiv⟩ ⟨5, hck⟩ = chain_13_G_i3_r8 from rfl]; dsimp only [chain_13_G_i3_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_G ⟨4, hiv⟩ ⟨0, hck⟩ = chain_13_G_i4_r3 from rfl]; dsimp only [chain_13_G_i4_r3]
        exact MultiRankShapeCert.directW (by omega) (22193 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r3_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨4, hiv⟩ ⟨1, hck⟩ = chain_13_G_i4_r4 from rfl]; dsimp only [chain_13_G_i4_r4]
        exact MultiRankShapeCert.schurW (by omega) (24129 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_13_r4_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨4, hiv⟩ ⟨2, hck⟩ = chain_13_G_i4_r5 from rfl]; dsimp only [chain_13_G_i4_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨4, hiv⟩ ⟨3, hck⟩ = chain_13_G_i4_r6 from rfl]; dsimp only [chain_13_G_i4_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨4, hiv⟩ ⟨4, hck⟩ = chain_13_G_i4_r7 from rfl]; dsimp only [chain_13_G_i4_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨4, hiv⟩ ⟨5, hck⟩ = chain_13_G_i4_r8 from rfl]; dsimp only [chain_13_G_i4_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_G ⟨5, hiv⟩ ⟨0, hck⟩ = chain_13_G_i5_r3 from rfl]; dsimp only [chain_13_G_i5_r3]
        exact MultiRankShapeCert.directW (by omega) (51707 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r3_w35_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨5, hiv⟩ ⟨1, hck⟩ = chain_13_G_i5_r4 from rfl]; dsimp only [chain_13_G_i5_r4]
        exact MultiRankShapeCert.schurW (by omega) (26693 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_13_r4_w35_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨5, hiv⟩ ⟨2, hck⟩ = chain_13_G_i5_r5 from rfl]; dsimp only [chain_13_G_i5_r5]
        exact MultiRankShapeCert.schurW (by omega) (7881 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_13_r5_w35_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨5, hiv⟩ ⟨3, hck⟩ = chain_13_G_i5_r6 from rfl]; dsimp only [chain_13_G_i5_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨5, hiv⟩ ⟨4, hck⟩ = chain_13_G_i5_r7 from rfl]; dsimp only [chain_13_G_i5_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨5, hiv⟩ ⟨5, hck⟩ = chain_13_G_i5_r8 from rfl]; dsimp only [chain_13_G_i5_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_G ⟨6, hiv⟩ ⟨0, hck⟩ = chain_13_G_i6_r3 from rfl]; dsimp only [chain_13_G_i6_r3]
        exact MultiRankShapeCert.directW (by omega) (11959 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r3_w19_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨6, hiv⟩ ⟨1, hck⟩ = chain_13_G_i6_r4 from rfl]; dsimp only [chain_13_G_i6_r4]
        exact MultiRankShapeCert.directW (by omega) (14971 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r4_w19_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨6, hiv⟩ ⟨2, hck⟩ = chain_13_G_i6_r5 from rfl]; dsimp only [chain_13_G_i6_r5]
        exact MultiRankShapeCert.schurW (by omega) (8649 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_13_r5_w19_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨6, hiv⟩ ⟨3, hck⟩ = chain_13_G_i6_r6 from rfl]; dsimp only [chain_13_G_i6_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨6, hiv⟩ ⟨4, hck⟩ = chain_13_G_i6_r7 from rfl]; dsimp only [chain_13_G_i6_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨6, hiv⟩ ⟨5, hck⟩ = chain_13_G_i6_r8 from rfl]; dsimp only [chain_13_G_i6_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_G ⟨7, hiv⟩ ⟨0, hck⟩ = chain_13_G_i7_r3 from rfl]; dsimp only [chain_13_G_i7_r3]
        exact MultiRankShapeCert.directW (by omega) (1571 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r3_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨7, hiv⟩ ⟨1, hck⟩ = chain_13_G_i7_r4 from rfl]; dsimp only [chain_13_G_i7_r4]
        exact MultiRankShapeCert.directW (by omega) (19667 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r4_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨7, hiv⟩ ⟨2, hck⟩ = chain_13_G_i7_r5 from rfl]; dsimp only [chain_13_G_i7_r5]
        exact MultiRankShapeCert.directW (by omega) (4924 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r5_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨7, hiv⟩ ⟨3, hck⟩ = chain_13_G_i7_r6 from rfl]; dsimp only [chain_13_G_i7_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨7, hiv⟩ ⟨4, hck⟩ = chain_13_G_i7_r7 from rfl]; dsimp only [chain_13_G_i7_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨7, hiv⟩ ⟨5, hck⟩ = chain_13_G_i7_r8 from rfl]; dsimp only [chain_13_G_i7_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_13_G ⟨8, hiv⟩ ⟨0, hck⟩ = chain_13_G_i8_r3 from rfl]; dsimp only [chain_13_G_i8_r3]
        exact MultiRankShapeCert.directW (by omega) (25733 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r3_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨8, hiv⟩ ⟨1, hck⟩ = chain_13_G_i8_r4 from rfl]; dsimp only [chain_13_G_i8_r4]
        exact MultiRankShapeCert.directW (by omega) (64429 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r4_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨8, hiv⟩ ⟨2, hck⟩ = chain_13_G_i8_r5 from rfl]; dsimp only [chain_13_G_i8_r5]
        exact MultiRankShapeCert.directW (by omega) (32263 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r5_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨8, hiv⟩ ⟨3, hck⟩ = chain_13_G_i8_r6 from rfl]; dsimp only [chain_13_G_i8_r6]
        exact MultiRankShapeCert.directW (by omega) (3231 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r6_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨8, hiv⟩ ⟨4, hck⟩ = chain_13_G_i8_r7 from rfl]; dsimp only [chain_13_G_i8_r7]
        exact MultiRankShapeCert.directW (by omega) (2064 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_13_r7_w7_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_13_G ⟨8, hiv⟩ ⟨5, hck⟩ = chain_13_G_i8_r8 from rfl]; dsimp only [chain_13_G_i8_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_thirteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w5_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_G, caps_13_w5_4] using hRle) (by simpa [capsOf_13_G, caps_13_w5_4] using hcap_ne) s hs
      simpa [Whi_13_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w13_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_G, caps_13_w13_8] using hRle) (by simpa [capsOf_13_G, caps_13_w13_8] using hcap_ne) s hs
      simpa [Whi_13_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w29_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_G, caps_13_w29_16] using hRle) (by simpa [capsOf_13_G, caps_13_w29_16] using hcap_ne) s hs
      simpa [Whi_13_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w2_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_G, caps_13_w2_1] using hRle) (by simpa [capsOf_13_G, caps_13_w2_1] using hcap_ne) s hs
      simpa [Whi_13_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w35_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_G, caps_13_w35_16] using hRle) (by simpa [capsOf_13_G, caps_13_w35_16] using hcap_ne) s hs
      simpa [Whi_13_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w19_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_G, caps_13_w19_8] using hRle) (by simpa [capsOf_13_G, caps_13_w19_8] using hcap_ne) s hs
      simpa [Whi_13_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w11_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_G, caps_13_w11_4] using hRle) (by simpa [capsOf_13_G, caps_13_w11_4] using hcap_ne) s hs
      simpa [Whi_13_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w7_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_G, caps_13_w7_2] using hRle) (by simpa [capsOf_13_G, caps_13_w7_2] using hcap_ne) s hs
      simpa [Whi_13_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_13_w13_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_13_G, caps_13_w13_2] using hRle) (by simpa [capsOf_13_G, caps_13_w13_2] using hcap_ne) s hs
      simpa [Whi_13_G] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_13_G_i0_r3_ok
      · exact chain_13_G_i0_r4_ok
      · exact chain_13_G_i0_r5_ok
      · exact chain_13_G_i0_r6_ok
      · exact chain_13_G_i0_r7_ok
      · exact chain_13_G_i0_r8_ok
    · interval_cases ck
      · exact chain_13_G_i1_r3_ok
      · exact chain_13_G_i1_r4_ok
      · exact chain_13_G_i1_r5_ok
      · exact chain_13_G_i1_r6_ok
      · exact chain_13_G_i1_r7_ok
      · exact chain_13_G_i1_r8_ok
    · interval_cases ck
      · exact chain_13_G_i2_r3_ok
      · exact chain_13_G_i2_r4_ok
      · exact chain_13_G_i2_r5_ok
      · exact chain_13_G_i2_r6_ok
      · exact chain_13_G_i2_r7_ok
      · exact chain_13_G_i2_r8_ok
    · interval_cases ck
      · exact chain_13_G_i3_r3_ok
      · exact chain_13_G_i3_r4_ok
      · exact chain_13_G_i3_r5_ok
      · exact chain_13_G_i3_r6_ok
      · exact chain_13_G_i3_r7_ok
      · exact chain_13_G_i3_r8_ok
    · interval_cases ck
      · exact chain_13_G_i4_r3_ok
      · exact chain_13_G_i4_r4_ok
      · exact chain_13_G_i4_r5_ok
      · exact chain_13_G_i4_r6_ok
      · exact chain_13_G_i4_r7_ok
      · exact chain_13_G_i4_r8_ok
    · interval_cases ck
      · exact chain_13_G_i5_r3_ok
      · exact chain_13_G_i5_r4_ok
      · exact chain_13_G_i5_r5_ok
      · exact chain_13_G_i5_r6_ok
      · exact chain_13_G_i5_r7_ok
      · exact chain_13_G_i5_r8_ok
    · interval_cases ck
      · exact chain_13_G_i6_r3_ok
      · exact chain_13_G_i6_r4_ok
      · exact chain_13_G_i6_r5_ok
      · exact chain_13_G_i6_r6_ok
      · exact chain_13_G_i6_r7_ok
      · exact chain_13_G_i6_r8_ok
    · interval_cases ck
      · exact chain_13_G_i7_r3_ok
      · exact chain_13_G_i7_r4_ok
      · exact chain_13_G_i7_r5_ok
      · exact chain_13_G_i7_r6_ok
      · exact chain_13_G_i7_r7_ok
      · exact chain_13_G_i7_r8_ok
    · interval_cases ck
      · exact chain_13_G_i8_r3_ok
      · exact chain_13_G_i8_r4_ok
      · exact chain_13_G_i8_r5_ok
      · exact chain_13_G_i8_r6_ok
      · exact chain_13_G_i8_r7_ok
      · exact chain_13_G_i8_r8_ok

end LonelyRunner.FourteenWCerts
