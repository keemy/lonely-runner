module

public import LonelyRunner.Sieve.FlagDispatch
public import LonelyRunner.Sieve.StagedCells
public import LonelyRunner.Sieve.SchurShapeWCertsLow15
public import LonelyRunner.Sieve.RelationCapsLow
public import LonelyRunner.Sieve.GenumCapsLow
public import LonelyRunner.Sieve.RelationRankSchur
public import LonelyRunner.Sieve.RelationRankLow
public import LonelyRunner.Sieve.ProductBoundExt

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 16` (`n = 15`) Certificates

Generated deterministically by `scripts/emit_multirank_w_certs.py`.
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 128,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 470.0000`
- **Track `P` (pure-kernel, zero `GenumCaps`):** `65` primes `[191..593]`, `ln(D · ∏ Q) = 396.2686 > B_tgt = 396.2400` across `3` `W`-intervals.
- **Track `G` (parameterized on `GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15`):** `65` primes `[181..587]`, `ln(D · ∏ Q) = 395.0819 > B_tgt = 395.0600` across `2` `W`-intervals.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.SixteenWCerts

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

/-! ## §1  Base Parameters (`D = 720720`, `M_15`) and Profile Row Caps -/

def facsBase15 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]

theorem checkDvdFacs_15_ok : PddWaste.checkDvdFacs 720720 facsBase15 = true := by
  decide +kernel

private theorem checkDvdFacs_one_ok : PddWaste.checkDvdFacs 1 [] = true := by
  decide +kernel

private theorem baseLcm_15_dvd_ce (v : Fin 15 → ℕ) (hv : IsCounterexample v) :
    720720 ∣ speedProd v := by
  rw [← baseLcm_fifteen]
  exact WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv

private theorem sharpM_15_bound_staged : ∀ x : ℝ, 0 < x → x ≤ 1 →
    x ^ 2 / (Staged.speedWeight x) ^ 15 ≤ (StagedCells.sharpM_15 : ℝ) := by
  intro x hx0 hx1
  simpa [Staged.speedWeight, WeightedRounding.speedWeight] using StagedCells.sharpM_15_bound x hx0 hx1

private theorem scCap15_P_rowCap_4 : ∀ a, 5 ≤ a → a ≤ 15 → scCap15 4 a ≤ 365 := by
  decide +kernel
private theorem scCap15_P_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 15 → scCap15 5 a ≤ 5475 := by
  decide +kernel
private theorem scCap15_P_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 15 → scCap15 6 a ≤ 73429 := by
  decide +kernel
private theorem scCap15_P_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 15 → scCap15 7 a ≤ 1180090 := by
  decide +kernel
private theorem scCap15_P_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 15 → scCap15 8 a ≤ 27163265 := by
  decide +kernel
private theorem scCap15_P_rowCap_9 : ∀ a, 10 ≤ a → a ≤ 15 → scCap15 9 a ≤ 38443359375 := by
  decide +kernel

/-- Unconditional `H₀ = 1133` `r = 0` shape inequality for any `n = 15` counterexample,
reusing the exact Bernstein brackets of `ProductBoundExtHigh.lean` (`ellipsoid_speed_product_bound_fifteen`). -/
theorem h0_shape_fifteen_1133 (v : Fin 15 → ℕ) (hv : IsCounterexample v)
    (k₀ : Fin 15) (hmax : ∀ k, v k ≤ v k₀) :
    let u : Fin 15 → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    let q : Fin 15 → ℝ := fun i => Staged.speedWeight (u i)
    ((1133 : ℚ) : ℝ) * (∏ i : Fin 15, u i) ^ ((2 : ℝ) / (15 : ℝ)) ≤
      (∑ i : Fin 15, u i ^ 2 / q i) * (∏ i : Fin 15, q i) := by
  refine h0_shape_of_ellipsoid_certs (n := 15) (K := 9) (p₁ := 119) (p₂ := 4) (pm := 1)
    (Cm := 70031722633168980542037331) (Cp := 154307806531156616568690494074802067540112106731255770572774) (H₀ := 1133)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hv.1 hv.2 k₀ hmax
  · -- Middle factor: `A = 134`, `B = 16`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 134) (B := 16) (r₁l := (27 / 367)) (r₁h := (22 / 299))
      (r₂l := (277 / 321)) (r₂h := (170 / 197)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (27 / 367 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (27 / 367 : ℝ) ^ 2 := by norm_num
        suffices h : (27 / 367 : ℝ) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (27 / 367 : ℝ) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((16 : ℝ) * ((27 / 367 : ℝ) - x) ^2 +
              (5372 / 367 : ℝ) * ((27 / 367 : ℝ) - x) * x +
              (208 / 134689 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (16 : ℝ) * ((27 / 367 : ℝ) - x) ^2 +
              (5372 / 367 : ℝ) * ((27 / 367 : ℝ) - x) * x +
              (208 / 134689 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (22 / 299 : ℝ) := by linarith
        have hb : 0 ≤ (277 / 321 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((277 / 321 : ℝ) - (22 / 299 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((277 / 321 : ℝ) - (22 / 299 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((277 / 321 : ℝ) - (22 / 299 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            (24 / 89401 : ℝ) * ((277 / 321 : ℝ) - x) ^2 +
              (15070156 / 95979 : ℝ) * ((277 / 321 : ℝ) - x) * (x - (22 / 299 : ℝ)) +
              (16 / 34347 : ℝ) * (x - (22 / 299 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (170 / 197 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (170 / 197 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (170 / 197 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (170 / 197 : ℝ)) ^ 2 *
            (-(2 * (134 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((134 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((104 / 38809 : ℝ) * ((1 : ℝ) - x) ^2 +
              (5372 / 197 : ℝ) * ((1 : ℝ) - x) * (x - (170 / 197 : ℝ)) +
              (32 : ℝ) * (x - (170 / 197 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (104 / 38809 : ℝ) * ((1 : ℝ) - x) ^2 +
              (5372 / 197 : ℝ) * ((1 : ℝ) - x) * (x - (170 / 197 : ℝ)) +
              (32 : ℝ) * (x - (170 / 197 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 135`, `Ap = 131`, `Bp = 28`, `Cp = 252`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 15) (M := 135) (Ap := 131) (Bp := 28) (Cp := 252)
      (z₁l := (27 / 185)) (z₁h := (47 / 322)) (z₂l := (84 / 95)) (z₂h := (275 / 311))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (27 / 185 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (27 / 185 : ℝ) ^ 5 := by norm_num
        suffices h : (27 / 185 : ℝ) ^ 5 * pairDerivPoly 15 135 131 28 252 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (27 / 185 : ℝ) ^ 5 * pairDerivPoly 15 135 131 28 252 x =
            -((94500 : ℝ) * ((27 / 185 : ℝ) - x) ^5 +
              (13307760 / 37 : ℝ) * ((27 / 185 : ℝ) - x) ^4 * x +
              (3507839244 / 6845 : ℝ) * ((27 / 185 : ℝ) - x) ^3 * x ^2 +
              (410208346224 / 1266325 : ℝ) * ((27 / 185 : ℝ) - x) ^2 * x ^3 +
              (89779672317816 / 1171350625 : ℝ) * ((27 / 185 : ℝ) - x) * x ^4 +
              (1828964333088 / 216699865625 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (94500 : ℝ) * ((27 / 185 : ℝ) - x) ^5 +
              (13307760 / 37 : ℝ) * ((27 / 185 : ℝ) - x) ^4 * x +
              (3507839244 / 6845 : ℝ) * ((27 / 185 : ℝ) - x) ^3 * x ^2 +
              (410208346224 / 1266325 : ℝ) * ((27 / 185 : ℝ) - x) ^2 * x ^3 +
              (89779672317816 / 1171350625 : ℝ) * ((27 / 185 : ℝ) - x) * x ^4 +
              (1828964333088 / 216699865625 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (47 / 322 : ℝ) := by linarith
        have hb : 0 ≤ (84 / 95 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((84 / 95 : ℝ) - (47 / 322 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((84 / 95 : ℝ) - (47 / 322 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((84 / 95 : ℝ) - (47 / 322 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x =
            (22922871975 / 61814638172 : ℝ) * ((84 / 95 : ℝ) - x) ^5 +
              (24732526876482454 / 63830332895 : ℝ) * ((84 / 95 : ℝ) - x) ^4 * (x - (47 / 322 : ℝ)) +
              (83144718261377273 / 75327722050 : ℝ) * ((84 / 95 : ℝ) - x) ^3 * (x - (47 / 322 : ℝ)) ^2 +
              (23225167688459949 / 22224017375 : ℝ) * ((84 / 95 : ℝ) - x) ^2 * (x - (47 / 322 : ℝ)) ^3 +
              (4312542882998214 / 13113550625 : ℝ) * ((84 / 95 : ℝ) - x) * (x - (47 / 322 : ℝ)) ^4 +
              (27256588884 / 7737809375 : ℝ) * (x - (47 / 322 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (275 / 311 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (275 / 311 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (275 / 311 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (275 / 311 : ℝ)) ^ 5 * pairDerivPoly 15 135 131 28 252 x =
            -((33617009042000 / 2909390022551 : ℝ) * ((1 : ℝ) - x) ^5 +
              (482936933704400 / 9354951841 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (275 / 311 : ℝ)) +
              (6407869851680 / 30080231 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (275 / 311 : ℝ)) ^2 +
              (31843154080 / 96721 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (275 / 311 : ℝ)) ^3 +
              (70227856 / 311 : ℝ) * ((1 : ℝ) - x) * (x - (275 / 311 : ℝ)) ^4 +
              (58000 : ℝ) * (x - (275 / 311 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (33617009042000 / 2909390022551 : ℝ) * ((1 : ℝ) - x) ^5 +
              (482936933704400 / 9354951841 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (275 / 311 : ℝ)) +
              (6407869851680 / 30080231 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (275 / 311 : ℝ)) ^2 +
              (31843154080 / 96721 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (275 / 311 : ℝ)) ^3 +
              (70227856 / 311 : ℝ) * ((1 : ℝ) - x) * (x - (275 / 311 : ℝ)) ^4 +
              (58000 : ℝ) * (x - (275 / 311 : ℝ)) ^5 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

/-! ## §2  Unconditional Prime-Free Multi-Rank Log Bound (`< 470.0000`) -/

def B_pf_fifteen_W : ℚ := 470

def caps_15_w15_2_pairs : List (ℕ × ℕ) :=
  [(9, 800), (9, 400), (67, 2000), (179, 4000), (227, 4000), (279, 4000), (21, 250), (399, 4000), (59, 500), (279, 2000), (331, 2000), (199, 1000), (981, 4000), (0, 1)]
def caps_15_w15_2 : List ℚ := ratCapsToList caps_15_w15_2_pairs
theorem caps_15_w15_2_ok : checkRatCapsNat 15 128 15 2 caps_15_w15_2_pairs = true := by
  decide +kernel

def chain_15_pf_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 821250 / 817,
  Dcell := 365,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000],
    B' := 48291 / 100,
    cert := { m := 965, r := 41 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 3003200000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 3 / 125, 53 / 2000, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48],
        ds := [2249 / 10000000, 579 / 1250000, 6177 / 10000000, 2059 / 2500000, 5491 / 5000000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000],
        B' := 23553 / 50,
        cert := { m := 942, r := 3 / 25, t := 2 }
      },
      closures := [
        ((1, 13), .dmax { m := 940, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 940, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 940, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 940, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 940, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 940, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 940, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 940, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 940, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 940, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 618010000000000000000000000000,
      nextRow := {
        Rs := [1 / 100, 1 / 50, 53 / 2000, 53 / 2000, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48],
        ds := [3347 / 10000000, 4463 / 10000000, 5951 / 10000000, 1587 / 2000000, 529 / 500000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000],
        B' := 46919 / 100,
        cert := { m := 938, r := 19 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 940, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 940, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 940, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 940, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 940, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 940, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 940, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 940, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_pf_i0_r4_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 1 []
      B_pf_fifteen_W none caps_15_w15_2 chain_15_pf_i0_r4 = true := by
  decide +kernel

def chain_15_pf_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 49275000 / 2509,
  Dcell := 5475,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000],
    B' := 4749 / 10,
    cert := { m := 949, r := 4 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 791570000000000000000000000000,
      nextRow := {
        Rs := [1 / 100, 1 / 50, 53 / 2000, 53 / 2000, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112],
        ds := [3347 / 10000000, 4463 / 10000000, 5951 / 10000000, 1587 / 2000000, 529 / 500000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000],
        B' := 46117 / 100,
        cert := { m := 922, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 940, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 940, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 940, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 940, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 940, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 940, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 940, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 940, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 940, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 940, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_pf_i0_r5_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 1 []
      B_pf_fifteen_W none caps_15_w15_2 chain_15_pf_i0_r5 = true := by
  decide +kernel

def chain_15_pf_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 132172200 / 383,
  Dcell := 73429,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000],
    B' := 462,
    cert := { m := 924, r := 0, t := 1 }
  },
  steps := []
}

theorem chain_15_pf_i0_r6_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 1 []
      B_pf_fifteen_W none caps_15_w15_2 chain_15_pf_i0_r6 = true := by
  decide +kernel

def chain_15_pf_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 885067500 / 121,
  Dcell := 1180090,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000],
    B' := 1787 / 4,
    cert := { m := 893, r := 1 / 2, t := 4 }
  },
  steps := []
}

theorem chain_15_pf_i0_r7_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 1 []
      B_pf_fifteen_W none caps_15_w15_2 chain_15_pf_i0_r7 = true := by
  decide +kernel

def chain_15_pf_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 244469385000 / 1093,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000],
    B' := 21533 / 50,
    cert := { m := 861, r := 8 / 25, t := 4 }
  },
  steps := []
}

theorem chain_15_pf_i0_r8_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 1 []
      B_pf_fifteen_W none caps_15_w15_2 chain_15_pf_i0_r8 = true := by
  decide +kernel

def chain_15_pf_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 14416259765625 / 34,
  Dcell := 38443359375,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000],
    B' := 44201 / 100,
    cert := { m := 884, r := 1 / 50, t := 2 }
  },
  steps := []
}

theorem chain_15_pf_i0_r9_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 1 []
      B_pf_fifteen_W none caps_15_w15_2 chain_15_pf_i0_r9 = true := by
  decide +kernel

private def Wlo_15_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_15_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 15 / 2

private def capsOf_15_pf (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_15_w15_2

private def chainOf_15_pf (iv : Fin 1) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_15_pf_i0_r4
  | _, 1 => chain_15_pf_i0_r5
  | _, 2 => chain_15_pf_i0_r6
  | _, 3 => chain_15_pf_i0_r7
  | _, 4 => chain_15_pf_i0_r8
  | _, _ => chain_15_pf_i0_r9

private def ivList_15_pf : List (Fin 1) := List.finRange 1

/-- **Unconditional Prime-Free Multi-Rank `W`-Sliced Log Bound for `n = 15` (`k = 16`):**
Proves `Real.log (speedProd v : ℝ) < 470.0000` with ZERO `GenumCaps` and ZERO `hcell`/`hcoloop`. -/
theorem log_speedProd_lt_fifteen_multirank_W
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 15 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_pf_fifteen_W : ℝ) := by
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 15) (M := 128)
    (by omega) hprev v hv hprim
    (D := 1) (N_Q := 1) (Q := ∅) (facs := [])
    (tab := GcdShiftGen.dmaxTable 15) (Mn := StagedCells.sharpM_15)
    (B_mid := B_pf_fifteen_W) (B_prior := none)
    (by omega) (by intro q hq; simp at hq) (by simp)
    checkDvdFacs_one_ok (by simp) GcdShiftGen.checkDmaxTable_15_ok sharpM_15_bound_staged
    (fun _ h => by cases h)
    ivList_15_pf Wlo_15_pf Whi_15_pf capsOf_15_pf (fun _ => Fin 6) chainOf_15_pf
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_15_pf], by norm_num [Wlo_15_pf]; linarith, by norm_num [Whi_15_pf]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 15 := by
      have h := rieszDelta_fifteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 15) (r_hi := 9) (by omega) hδ
      scCap15 38443359375 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap15 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap15 r a ≤ (chainOf_15_pf iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap15 4 a ≤ 365 := scCap15_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap15 5 a ≤ 5475 := scCap15_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap15 6 a ≤ 73429 := scCap15_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap15 7 a ≤ 1180090 := scCap15_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap15 8 a ≤ 27163265 := scCap15_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap15 9 a ≤ 38443359375 := scCap15_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_15_pf iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 15) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_15_pf iv ⟨5, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_15_pf iv ⟨5, by omega⟩).Dcell = 38443359375 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_15_pf ⟨0, hiv⟩ ⟨0, hck⟩ = chain_15_pf_i0_r4 from rfl]; dsimp only [chain_15_pf_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (1634 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_pf ⟨0, hiv⟩ ⟨1, hck⟩ = chain_15_pf_i0_r5 from rfl]; dsimp only [chain_15_pf_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (2509 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_pf ⟨0, hiv⟩ ⟨2, hck⟩ = chain_15_pf_i0_r6 from rfl]; dsimp only [chain_15_pf_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (383 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_pf ⟨0, hiv⟩ ⟨3, hck⟩ = chain_15_pf_i0_r7 from rfl]; dsimp only [chain_15_pf_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (726 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_pf ⟨0, hiv⟩ ⟨4, hck⟩ = chain_15_pf_i0_r8 from rfl]; dsimp only [chain_15_pf_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (1093 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_pf ⟨0, hiv⟩ ⟨5, hck⟩ = chain_15_pf_i0_r9 from rfl]; dsimp only [chain_15_pf_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (408 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_15_w15_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_15_pf, caps_15_w15_2] using hRle) (by simpa [capsOf_15_pf, caps_15_w15_2] using hcap_ne) s hs
      simpa [Whi_15_pf] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_15_pf_i0_r4_ok
      · exact chain_15_pf_i0_r5_ok
      · exact chain_15_pf_i0_r6_ok
      · exact chain_15_pf_i0_r7_ok
      · exact chain_15_pf_i0_r8_ok
      · exact chain_15_pf_i0_r9_ok

/-! ## §3  Track `P` (Pure-Kernel, Zero `GenumCaps`, `65` primes, `B_tgt = 396.2400`) -/

def B_tgt_fifteen_W_P : ℚ := 9906 / 25
def primes_fifteen_W_P : List ℕ := [
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373,
  379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 569, 571, 577, 587,
  593
]
def NQ_fifteen_W_P : ℕ := 17357138320656040242539354018554786501740890962235396148762592755294662706632503025527053117166951458065802690757732640283824239081901322950517594240547318857445207687
def modulus_fifteen_W_P : ℕ := 12509636730463221323602963228252805727534694934302294712336175850595969305924177580557857722604565254857185315282913068505357805591107921476897040521047263646937910084174640

theorem primes_fifteen_W_P_primeCert_ok :
    StagedCells.checkPrimeCert 720720 B_tgt_fifteen_W_P primes_fifteen_W_P
      397 16 47 1000 modulus_fifteen_W_P = true := by
  decide +kernel

private theorem mod_fifteen_W_P_eq : 720720 * NQ_fifteen_W_P = modulus_fifteen_W_P := by
  decide +kernel

def B_mid0_fifteen_W_P : ℚ := 447

def chain_15_P_m0_r0 : WIntervalChainRat := {
  r := 0,
  X := 900 / 1133,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
    B' := 12383 / 25,
    cert := { m := 990, r := 16 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 54473000000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 1 / 50, 53 / 2000, 17 / 500, 11 / 250, 7 / 125, 1 / 16, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [347 / 5000000, 661 / 2000000, 10273 / 10000000, 6849 / 5000000, 2283 / 1250000, 6689 / 2500000, 1427 / 400000, 47567 / 10000000, 10203 / 1000000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 48503 / 100,
        cert := { m := 970, r := 3 / 50, t := 2 }
      },
      closures := [
        ((2, 13), .dmax { m := 894, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 894, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((5, 9), .pdd (427000) { m := 990, r := 0, t := 1 } 496 0 0 1),
        ((5, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((6, 8), .pdd (2870000) { m := 990, r := 0, t := 1 } 496 0 0 1),
        ((6, 9), .pdd (905000) { m := 990, r := 0, t := 1 } 496 0 0 1),
        ((7, 7), .pdd (25500000) { m := 990, r := 3 / 5, t := 2 } 496 2 34 100),
        ((7, 8), .pdd (5450000) { m := 990, r := 0, t := 1 } 496 0 0 1)
      ]
    },
    {
      lamPrev := 13797000000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 27 / 2000, 1 / 50, 53 / 2000, 69 / 2000, 11 / 250, 113 / 2000, 71 / 1000, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [347 / 5000000, 3279 / 5000000, 1749 / 2000000, 1511 / 1250000, 9759 / 5000000, 29827 / 10000000, 8797 / 2000000, 58647 / 10000000, 78197 / 10000000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 47957 / 100,
        cert := { m := 959, r := 7 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 894, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 894, r := 0, t := 1 }),
        ((5, 8), .pdd (508000) { m := 970, r := 0, t := 1 } 486 32 3 100),
        ((5, 9), .pdd (181000) { m := 970, r := 0, t := 1 } 486 0 0 1),
        ((5, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((7, 7), .pdd (8200000) { m := 970, r := 0, t := 1 } 486 0 0 1),
        ((7, 8), .pdd (2050000) { m := 970, r := 0, t := 1 } 486 0 0 1),
        ((8, 6), .pdd (97400000) { m := 970, r := 0, t := 1 } 486 16 606 10000),
        ((8, 7), .pdd (13900000) { m := 970, r := 0, t := 1 } 486 0 0 1)
      ]
    },
    {
      lamPrev := 6668900000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 1 / 50, 53 / 2000, 1 / 25, 101 / 2000, 113 / 2000, 147 / 2000, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [347 / 5000000, 3279 / 5000000, 1749 / 2000000, 1511 / 1250000, 23871 / 10000000, 31829 / 10000000, 42439 / 10000000, 28293 / 5000000, 9431 / 1250000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 23919 / 50,
        cert := { m := 956, r := 19 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 894, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 894, r := 0, t := 1 }),
        ((5, 8), .pdd (236000) { m := 959, r := 0, t := 1 } 480 1 4 10),
        ((5, 9), .pdd (89400) { m := 959, r := 0, t := 1 } 480 0 0 1),
        ((5, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((6, 7), .pdd (1830000) { m := 959, r := 0, t := 1 } 480 4 107 1000),
        ((6, 8), .pdd (498000) { m := 959, r := 0, t := 1 } 480 0 0 1),
        ((6, 9), .pdd (189000) { m := 959, r := 0, t := 1 } 480 0 0 1),
        ((8, 6), .pdd (43500000) { m := 959, r := 0, t := 1 } 480 0 0 1),
        ((8, 7), .pdd (6990000) { m := 959, r := 0, t := 1 } 480 0 0 1)
      ]
    },
    {
      lamPrev := 5688800000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 29 / 2000, 1 / 50, 53 / 2000, 83 / 2000, 13 / 250, 113 / 2000, 147 / 2000, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [809 / 10000000, 6509 / 10000000, 8679 / 10000000, 1511 / 1250000, 23871 / 10000000, 31829 / 10000000, 42439 / 10000000, 28293 / 5000000, 9431 / 1250000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 23867 / 50,
        cert := { m := 954, r := 17 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 894, r := 0, t := 1 }),
        ((5, 8), .pdd (198000) { m := 956, r := 7 / 10, t := 2 } 479 2 31 100),
        ((5, 9), .pdd (76100) { m := 956, r := 0, t := 1 } 479 0 0 1),
        ((5, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((6, 7), .pdd (1510000) { m := 956, r := 7 / 10, t := 2 } 479 4 15 100),
        ((6, 8), .pdd (420000) { m := 956, r := 0, t := 1 } 479 0 0 1),
        ((6, 9), .pdd (161000) { m := 956, r := 0, t := 1 } 479 0 0 1)
      ]
    },
    {
      lamPrev := 4954300000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 29 / 2000, 1 / 50, 11 / 400, 43 / 1000, 107 / 2000, 113 / 2000, 147 / 2000, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [809 / 10000000, 6509 / 10000000, 8679 / 10000000, 1781 / 1250000, 23647 / 10000000, 3153 / 1000000, 42041 / 10000000, 11211 / 2000000, 3737 / 500000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 23823 / 50,
        cert := { m := 952, r := 23 / 25, t := 6 }
      },
      closures := [
        ((4, 9), .pdd (37900) { m := 954, r := 3 / 5, t := 2 } 478 2 33 100),
        ((4, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((5, 8), .pdd (169000) { m := 954, r := 3 / 5, t := 4 } 478 16 412 10000),
        ((5, 9), .pdd (65700) { m := 954, r := 0, t := 1 } 478 0 0 1),
        ((5, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((6, 7), .pdd (1270000) { m := 954, r := 3 / 5, t := 2 } 478 4 16 100),
        ((6, 8), .pdd (359000) { m := 954, r := 0, t := 1 } 478 0 0 1),
        ((6, 9), .pdd (139000) { m := 954, r := 0, t := 1 } 478 0 0 1)
      ]
    },
    {
      lamPrev := 4406100000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 29 / 2000, 1 / 50, 57 / 2000, 11 / 250, 11 / 200, 29 / 500, 147 / 2000, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [999 / 10000000, 6427 / 10000000, 857 / 1000000, 2061 / 1250000, 4683 / 2000000, 31221 / 10000000, 10407 / 2500000, 3469 / 625000, 37003 / 5000000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 9487 / 20,
        cert := { m := 948, r := 7 / 10, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 894, r := 0, t := 1 }),
        ((4, 9), .pdd (33600) { m := 952, r := 23 / 25, t := 4 } 477 32 168 10000),
        ((4, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((5, 8), .pdd (150000) { m := 952, r := 9 / 10, t := 4 } 477 4 13 100),
        ((5, 9), .pdd (58800) { m := 952, r := 0, t := 1 } 477 0 0 1),
        ((5, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((6, 7), .pdd (1090000) { m := 952, r := 9 / 10, t := 4 } 477 4 135 1000),
        ((6, 8), .pdd (312000) { m := 952, r := 0, t := 1 } 477 0 0 1),
        ((6, 9), .pdd (122000) { m := 952, r := 0, t := 1 } 477 0 0 1),
        ((7, 6), .pdd (17600000) { m := 952, r := 9 / 10, t := 2 } 477 4 135 1000),
        ((7, 7), .pdd (3040000) { m := 952, r := 0, t := 1 } 477 0 0 1),
        ((7, 8), .pdd (868000) { m := 952, r := 0, t := 1 } 477 0 0 1)
      ]
    },
    {
      lamPrev := 3322400000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 1 / 50, 3 / 100, 11 / 250, 113 / 2000, 123 / 2000, 147 / 2000, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1439 / 10000000, 6239 / 10000000, 8319 / 10000000, 4371 / 2500000, 1457 / 625000, 31083 / 10000000, 8289 / 2000000, 2763 / 500000, 921 / 125000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 23589 / 50,
        cert := { m := 943, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 894, r := 0, t := 1 }),
        ((4, 9), .pdd (26300) { m := 948, r := 0, t := 1 } 475 1 65 100),
        ((4, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((6, 7), .pdd (821000) { m := 948, r := 0, t := 1 } 475 1 6 10),
        ((6, 8), .pdd (242000) { m := 948, r := 0, t := 1 } 475 0 0 1),
        ((6, 9), .pdd (97500) { m := 948, r := 0, t := 1 } 475 0 0 1),
        ((7, 6), .pdd (11600000) { m := 948, r := 7 / 10, t := 2 } 475 4 16 100),
        ((7, 7), .pdd (2090000) { m := 948, r := 0, t := 1 } 475 0 0 1),
        ((7, 8), .pdd (619000) { m := 948, r := 0, t := 1 } 475 0 0 1)
      ]
    },
    {
      lamPrev := 2359700000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 1 / 50, 33 / 1000, 11 / 250, 113 / 2000, 133 / 2000, 147 / 2000, 43 / 500, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1439 / 10000000, 6239 / 10000000, 8319 / 10000000, 20193 / 10000000, 1077 / 400000, 359 / 100000, 47867 / 10000000, 63823 / 10000000, 42549 / 5000000, 138173 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 4671 / 10,
        cert := { m := 934, r := 1 / 5, t := 4 }
      },
      closures := [
        ((4, 9), .pdd (18710) { m := 943, r := 14 / 25, t := 4 } 472 8 275 10000),
        ((4, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((7, 6), .pdd (6870000) { m := 943, r := 1 / 2, t := 4 } 472 1 22 100),
        ((7, 7), .pdd (1310000) { m := 943, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (402000) { m := 943, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (351000000) { m := 943, r := 1 / 2, t := 4 } 472 2 11 100),
        ((9, 6), .pdd (28900000) { m := 943, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 1264300000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 23 / 1000, 17 / 500, 11 / 250, 113 / 2000, 147 / 2000, 147 / 2000, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1439 / 10000000, 6969 / 10000000, 3187 / 2500000, 10107 / 5000000, 3369 / 1250000, 35937 / 10000000, 11979 / 2500000, 3993 / 625000, 5837 / 625000, 124523 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 46311 / 100,
        cert := { m := 926, r := 11 / 50, t := 4 }
      },
      closures := [
        ((3, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 894, r := 0, t := 1 }),
        ((4, 9), .pdd (12300) { m := 934, r := 0, t := 1 } 468 0 0 1),
        ((4, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((7, 6), .pdd (2930000) { m := 934, r := 0, t := 1 } 468 1 9 10),
        ((7, 7), .pdd (617000) { m := 934, r := 0, t := 1 } 468 0 0 1),
        ((7, 8), .pdd (204000) { m := 934, r := 0, t := 1 } 468 0 0 1),
        ((9, 5), .pdd (112000000) { m := 934, r := 0, t := 1 } 468 4 22 100),
        ((9, 6), .pdd (10800000) { m := 934, r := 0, t := 1 } 468 0 0 1)
      ]
    },
    {
      lamPrev := 742990000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 31 / 2000, 13 / 500, 17 / 500, 9 / 200, 113 / 2000, 147 / 2000, 31 / 400, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1439 / 10000000, 8169 / 10000000, 981 / 625000, 20929 / 10000000, 27983 / 10000000, 37311 / 10000000, 49749 / 10000000, 16583 / 2500000, 88443 / 10000000, 4717 / 400000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 45979 / 100,
        cert := { m := 919, r := 29 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 894, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 894, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 894, r := 0, t := 1 }),
        ((5, 7), .pdd (119000) { m := 926, r := 0, t := 1 } 464 4 22 100),
        ((5, 8), .pdd (41700) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((5, 9), .pdd (19100) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((5, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((8, 5), .pdd (40400000) { m := 926, r := 1 / 5, t := 2 } 464 16 55 1000),
        ((8, 6), .pdd (4410000) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((8, 7), .pdd (1010000) { m := 926, r := 0, t := 1 } 464 0 0 1)
      ]
    },
    {
      lamPrev := 477120000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 9 / 500, 53 / 2000, 69 / 2000, 101 / 2000, 59 / 1000, 147 / 2000, 43 / 500, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [2249 / 10000000, 2677 / 2500000, 116 / 78125, 9899 / 5000000, 6971 / 2500000, 37179 / 10000000, 49573 / 10000000, 33049 / 5000000, 88131 / 10000000, 29377 / 2500000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 45541 / 100,
        cert := { m := 910, r := 41 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 894, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 894, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 894, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 894, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 894, r := 0, t := 1 }),
        ((4, 8), .pdd (13900) { m := 919, r := 1 / 2, t := 2 } 460 1 2 10),
        ((4, 9), .pdd (6640) { m := 919, r := 0, t := 1 } 460 0 0 1),
        ((4, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((5, 7), .pdd (67700) { m := 919, r := 29 / 50, t := 2 } 460 1 2 10),
        ((5, 8), .pdd (25000) { m := 919, r := 0, t := 1 } 460 0 0 1),
        ((5, 9), .pdd (11900) { m := 919, r := 0, t := 1 } 460 0 0 1),
        ((5, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((6, 6), .pdd (627000) { m := 919, r := 1 / 2, t := 2 } 460 1 2 10),
        ((6, 7), .pdd (155000) { m := 919, r := 0, t := 1 } 460 0 0 1),
        ((6, 8), .pdd (57300) { m := 919, r := 0, t := 1 } 460 0 0 1),
        ((6, 9), .pdd (27300) { m := 919, r := 0, t := 1 } 460 0 0 1),
        ((8, 5), .pdd (17600000) { m := 919, r := 1 / 2, t := 2 } 460 1 2 10),
        ((8, 6), .pdd (2140000) { m := 919, r := 0, t := 1 } 460 0 0 1),
        ((8, 7), .pdd (528000) { m := 919, r := 0, t := 1 } 460 0 0 1)
      ]
    },
    {
      lamPrev := 265850000000000000000000000000,
      nextRow := {
        Rs := [1 / 100, 1 / 50, 53 / 2000, 81 / 2000, 227 / 4000, 137 / 2000, 147 / 2000, 97 / 1000, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [3999 / 10000000, 10323 / 10000000, 3441 / 2500000, 20841 / 10000000, 27789 / 10000000, 9263 / 2500000, 49403 / 10000000, 65871 / 10000000, 87829 / 10000000, 58553 / 5000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 4517 / 10,
        cert := { m := 903, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 894, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 894, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 894, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 894, r := 0, t := 1 }),
        ((4, 8), .pdd (7420) { m := 910, r := 4 / 5, t := 2 } 456 4 147 1000),
        ((4, 9), .pdd (3720) { m := 910, r := 0, t := 1 } 456 0 0 1),
        ((4, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((5, 7), .pdd (34300) { m := 910, r := 0, t := 1 } 456 1 5 10),
        ((5, 8), .pdd (13600) { m := 910, r := 0, t := 1 } 456 0 0 1),
        ((5, 9), .pdd (6810) { m := 910, r := 0, t := 1 } 456 0 0 1),
        ((5, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((6, 6), .pdd (259200) { m := 910, r := 4 / 5, t := 4 } 456 32 184 10000),
        ((6, 7), .pdd (70400) { m := 910, r := 0, t := 1 } 456 0 0 1),
        ((6, 8), .pdd (27900) { m := 910, r := 0, t := 1 } 456 0 0 1),
        ((6, 9), .pdd (14000) { m := 910, r := 0, t := 1 } 456 0 0 1),
        ((8, 5), .pdd (6170000) { m := 910, r := 0, t := 1 } 456 1 5 10),
        ((8, 6), .pdd (865000) { m := 910, r := 0, t := 1 } 456 0 0 1),
        ((8, 7), .pdd (235000) { m := 910, r := 0, t := 1 } 456 0 0 1)
      ]
    },
    {
      lamPrev := 162230000000000000000000000000,
      nextRow := {
        Rs := [1 / 100, 1 / 50, 53 / 2000, 11 / 250, 227 / 4000, 279 / 4000, 151 / 2000, 97 / 1000, 97 / 1000, 231 / 2000, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [3999 / 10000000, 10323 / 10000000, 3441 / 2500000, 25131 / 10000000, 33509 / 10000000, 44679 / 10000000, 59573 / 10000000, 79431 / 10000000, 26477 / 2500000, 78617 / 5000000, 222617 / 10000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 11096 / 25,
        cert := { m := 887, r := 17 / 25, t := 4 }
      },
      closures := [
        ((4, 8), .pdd (4680) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((4, 9), .pdd (2450) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((4, 10), .dmax { m := 894, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 894, r := 0, t := 1 }),
        ((6, 6), .pdd (154000) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((6, 7), .pdd (45300) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((6, 8), .pdd (19000) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((6, 9), .pdd (9940) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((7, 5), .pdd (2340000) { m := 903, r := 2 / 5, t := 2 } 452 1 3 10),
        ((7, 6), .pdd (370000) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((7, 7), .pdd (109000) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((7, 8), .pdd (45700) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((10, 4), .pdd (306000000) { m := 903, r := 2 / 5, t := 4 } 452 8 375 10000),
        ((10, 5), .pdd (13900000) { m := 903, r := 0, t := 1 } 452 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_m0_r0_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_mid0_fifteen_W_P none caps_15_w15_2 chain_15_P_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_fifteen_W_P_m0
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 15 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fifteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 15 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_fifteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 720720 B_tgt_fifteen_W_P primes_fifteen_W_P
    397 16 47 1000 modulus_fifteen_W_P primes_fifteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_fifteen_W_P.toFinset, q) = NQ_fifteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 720720) (hpc.2.2.1.trans mod_fifteen_W_P_eq.symm)
  have hdvd : 720720 * NQ_fifteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_15_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 15) (M := 128)
    (by omega) hprev v hv hprim
    (D := 720720) (N_Q := NQ_fifteen_W_P) (Q := primes_fifteen_W_P.toFinset) (facs := facsBase15)
    (tab := GcdShiftGen.dmaxTable 15) (Mn := StagedCells.sharpM_15)
    (B_mid := B_mid0_fifteen_W_P) (H0 := 1133) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_15_ok hdvd GcdShiftGen.checkDmaxTable_15_ok sharpM_15_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_15_w15_2 chain_15_P_m0_r0
    rfl (by norm_num [chain_15_P_m0_r0]) rfl (by norm_num [chain_15_P_m0_r0])
    (fun k₀ hmax => h0_shape_fifteen_1133 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_15_P_m0_r0, caps_15_w15_2] using rppAllOKWRat_of_checkRatCapsNat caps_15_w15_2_ok j hj1 hjle R hR0
        (by simpa [caps_15_w15_2] using hRle) (by simpa [caps_15_w15_2] using hcap_ne) s hs)
    chain_15_P_m0_r0_ok

def B_mid1_fifteen_W_P : ℚ := 445

def chain_15_P_m1_r0 : WIntervalChainRat := {
  r := 0,
  X := 900 / 1133,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
    B' := 12383 / 25,
    cert := { m := 990, r := 16 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 54473000000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 1 / 50, 53 / 2000, 17 / 500, 11 / 250, 113 / 2000, 67 / 1000, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [347 / 5000000, 661 / 2000000, 10273 / 10000000, 6849 / 5000000, 2283 / 1250000, 7799 / 2500000, 43761 / 10000000, 14587 / 2500000, 39361 / 5000000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 1931 / 4,
        cert := { m := 965, r := 1 / 2, t := 6 }
      },
      closures := [
        ((2, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((5, 9), .pdd (1290) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 8), .pdd (3910) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 9), .pdd (2730) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((7, 7), .pdd (11900) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((7, 8), .pdd (7260) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 6), .pdd (48700) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 7), .pdd (23800) { m := 894, r := 0, t := 1 } 447 0 0 1)
      ]
    },
    {
      lamPrev := 10193000000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 7 / 500, 1 / 50, 53 / 2000, 83 / 2000, 53 / 1000, 23 / 400, 147 / 2000, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [347 / 5000000, 3279 / 5000000, 1749 / 2000000, 1511 / 1250000, 23871 / 10000000, 31829 / 10000000, 42439 / 10000000, 28293 / 5000000, 9431 / 1250000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 23919 / 50,
        cert := { m := 956, r := 19 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((5, 8), .pdd (2250) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 9), .pdd (1480) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 7), .pdd (8120) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 8), .pdd (4580) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 9), .pdd (3010) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((7, 6), .pdd (48700) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((7, 7), .pdd (21400) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((7, 8), .pdd (12100) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 6), .pdd (78300) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 7), .pdd (34400) { m := 894, r := 0, t := 1 } 447 0 0 1)
      ]
    },
    {
      lamPrev := 5688800000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 1 / 50, 59 / 2000, 11 / 250, 113 / 2000, 8 / 125, 147 / 2000, 17 / 200, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [347 / 5000000, 3279 / 5000000, 1749 / 2000000, 2351 / 1250000, 26359 / 10000000, 17573 / 5000000, 23431 / 5000000, 62483 / 10000000, 83311 / 10000000, 145013 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 47279 / 100,
        cert := { m := 945, r := 29 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 9), .pdd (864) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((5, 8), .pdd (2460) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 9), .pdd (1590) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 7), .pdd (8840) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 8), .pdd (4850) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 9), .pdd (3120) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((7, 6), .pdd (48300) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((7, 7), .pdd (20500) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((7, 8), .pdd (11200) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((9, 5), .pdd (723000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((9, 6), .pdd (192000) { m := 894, r := 0, t := 1 } 447 0 0 1)
      ]
    },
    {
      lamPrev := 2698800000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 29 / 2000, 1 / 50, 17 / 500, 11 / 250, 113 / 2000, 73 / 1000, 147 / 2000, 193 / 2000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1209 / 10000000, 6337 / 10000000, 169 / 200000, 20749 / 10000000, 13833 / 5000000, 4611 / 1250000, 1537 / 312500, 65579 / 10000000, 5837 / 625000, 124523 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 11681 / 25,
        cert := { m := 934, r := 12 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 9), .pdd (880) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((7, 6), .pdd (48500) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((7, 7), .pdd (19600) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((7, 8), .pdd (10400) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((9, 5), .pdd (717000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((9, 6), .pdd (178000) { m := 894, r := 0, t := 1 } 447 0 0 1)
      ]
    },
    {
      lamPrev := 1287600000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 43 / 2000, 17 / 500, 11 / 250, 113 / 2000, 147 / 2000, 31 / 400, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1439 / 10000000, 6969 / 10000000, 5039 / 5000000, 10667 / 5000000, 14223 / 5000000, 4741 / 1250000, 50571 / 10000000, 67429 / 10000000, 44953 / 5000000, 959 / 80000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 23171 / 50,
        cert := { m := 926, r := 21 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((7, 6), .pdd (65900) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((7, 7), .pdd (25400) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((7, 8), .pdd (13000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 5), .pdd (716000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 6), .pdd (167000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 7), .pdd (64400) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((9, 5), .pdd (1040000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((9, 6), .pdd (243000) { m := 894, r := 0, t := 1 } 447 0 0 1)
      ]
    },
    {
      lamPrev := 774420000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 3 / 125, 17 / 500, 97 / 2000, 23 / 400, 147 / 2000, 17 / 200, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1439 / 10000000, 6969 / 10000000, 3657 / 2500000, 211 / 100000, 14067 / 5000000, 4689 / 1250000, 50017 / 10000000, 6669 / 1000000, 88921 / 10000000, 59281 / 5000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 46121 / 100,
        cert := { m := 922, r := 21 / 50, t := 4 }
      },
      closures := [
        ((3, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((5, 7), .pdd (8000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 8), .pdd (4000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 9), .pdd (2390) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 6), .pdd (48160) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 7), .pdd (18000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 8), .pdd (9000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 9), .pdd (5380) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 5), .pdd (722000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 6), .pdd (161000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 7), .pdd (60200) { m := 894, r := 0, t := 1 } 447 0 0 1)
      ]
    },
    {
      lamPrev := 576330000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 31 / 2000, 13 / 500, 7 / 200, 103 / 2000, 61 / 1000, 147 / 2000, 9 / 100, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1439 / 10000000, 8169 / 10000000, 1967 / 1250000, 10491 / 5000000, 3497 / 1250000, 18651 / 5000000, 49737 / 10000000, 16579 / 2500000, 44211 / 5000000, 14737 / 1250000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 11494 / 25,
        cert := { m := 919, r := 13 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 8), .pdd (2240) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((4, 9), .pdd (1330) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((5, 7), .pdd (8040) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 8), .pdd (3970) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 9), .pdd (2350) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 6), .pdd (48400) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 7), .pdd (17800) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 8), .pdd (8760) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 9), .pdd (5180) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 5), .pdd (718000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 6), .pdd (156000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 7), .pdd (57300) { m := 894, r := 0, t := 1 } 447 0 0 1)
      ]
    },
    {
      lamPrev := 475400000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 33 / 2000, 53 / 2000, 73 / 2000, 107 / 2000, 127 / 2000, 147 / 2000, 187 / 2000, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1689 / 10000000, 9199 / 10000000, 15689 / 10000000, 20919 / 10000000, 6973 / 2500000, 3719 / 1000000, 49587 / 10000000, 16529 / 2500000, 17631 / 2000000, 117541 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 9157 / 20,
        cert := { m := 915, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 8), .pdd (2250) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((4, 9), .pdd (1320) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((5, 7), .pdd (8090) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 8), .pdd (3950) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 9), .pdd (2320) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 6), .pdd (48400) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 7), .pdd (17500) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 8), .pdd (8570) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 9), .pdd (5040) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 5), .pdd (714000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 6), .pdd (153000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 7), .pdd (55300) { m := 894, r := 0, t := 1 } 447 0 0 1)
      ]
    },
    {
      lamPrev := 368450000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 9 / 500, 53 / 2000, 39 / 1000, 227 / 4000, 67 / 1000, 147 / 2000, 97 / 1000, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [2249 / 10000000, 2677 / 2500000, 1891 / 1250000, 20841 / 10000000, 27789 / 10000000, 9263 / 2500000, 49403 / 10000000, 65871 / 10000000, 87829 / 10000000, 58553 / 5000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 45503 / 100,
        cert := { m := 910, r := 3 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 8), .pdd (2230) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((4, 9), .pdd (1300) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((5, 7), .pdd (8030) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 8), .pdd (3880) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 9), .pdd (2260) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((5, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 6), .pdd (48300) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 7), .pdd (17200) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 8), .pdd (8330) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 9), .pdd (4850) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 5), .pdd (737000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 6), .pdd (154000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((8, 7), .pdd (54900) { m := 894, r := 0, t := 1 } 447 0 0 1)
      ]
    },
    {
      lamPrev := 253020000000000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 1 / 50, 53 / 2000, 17 / 400, 227 / 4000, 279 / 4000, 147 / 2000, 97 / 1000, 97 / 1000, 221 / 2000, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [3239 / 10000000, 1331 / 1250000, 7099 / 5000000, 11817 / 5000000, 3939 / 1250000, 1313 / 312500, 28011 / 5000000, 9337 / 1250000, 19919 / 2000000, 66397 / 5000000, 267813 / 10000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 2238 / 5,
        cert := { m := 895, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 8), .pdd (2240) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((4, 9), .pdd (1280) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 6), .pdd (52400) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 7), .pdd (18200) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 8), .pdd (8660) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((6, 9), .pdd (4970) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((10, 4), .pdd (63900000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((10, 5), .pdd (4300000) { m := 894, r := 0, t := 1 } 447 0 0 1)
      ]
    },
    {
      lamPrev := 93924000000000000000000000000,
      nextRow := {
        Rs := [1 / 100, 1 / 50, 7 / 250, 11 / 250, 227 / 4000, 279 / 4000, 21 / 250, 97 / 1000, 199 / 2000, 53 / 400, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [3999 / 10000000, 2931 / 2500000, 977 / 625000, 26313 / 10000000, 7017 / 2000000, 2339 / 500000, 31187 / 5000000, 41583 / 5000000, 110889 / 10000000, 38593 / 2500000, 20583 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 44059 / 100,
        cert := { m := 881, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 9), .pdd (853) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((3, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 8), .pdd (2950) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((4, 9), .pdd (1630) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((7, 5), .pdd (806000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((7, 6), .pdd (149000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((7, 7), .pdd (48900) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((7, 8), .pdd (22100) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((9, 4), .pdd (64200000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((9, 5), .pdd (3790000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((9, 6), .pdd (703000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((10, 4), .pdd (64900000) { m := 894, r := 0, t := 1 } 447 0 0 1),
        ((10, 5), .pdd (3830000) { m := 894, r := 0, t := 1 } 447 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_m1_r0_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_mid1_fifteen_W_P (some B_mid0_fifteen_W_P) caps_15_w15_2 chain_15_P_m1_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_fifteen_W_P_m1
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 15 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fifteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 15 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_fifteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 720720 B_tgt_fifteen_W_P primes_fifteen_W_P
    397 16 47 1000 modulus_fifteen_W_P primes_fifteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_fifteen_W_P.toFinset, q) = NQ_fifteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 720720) (hpc.2.2.1.trans mod_fifteen_W_P_eq.symm)
  have hdvd : 720720 * NQ_fifteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_15_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 15) (M := 128)
    (by omega) hprev v hv hprim
    (D := 720720) (N_Q := NQ_fifteen_W_P) (Q := primes_fifteen_W_P.toFinset) (facs := facsBase15)
    (tab := GcdShiftGen.dmaxTable 15) (Mn := StagedCells.sharpM_15)
    (B_mid := B_mid1_fifteen_W_P) (H0 := 1133) (B_prior := (some B_mid0_fifteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_15_ok hdvd GcdShiftGen.checkDmaxTable_15_ok sharpM_15_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_fifteen_W_P_m0 hprev hprime_divs v hv hprim) (by norm_num)
    caps_15_w15_2 chain_15_P_m1_r0
    rfl (by norm_num [chain_15_P_m1_r0]) rfl (by norm_num [chain_15_P_m1_r0])
    (fun k₀ hmax => h0_shape_fifteen_1133 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_15_P_m1_r0, caps_15_w15_2] using rppAllOKWRat_of_checkRatCapsNat caps_15_w15_2_ok j hj1 hjle R hR0
        (by simpa [caps_15_w15_2] using hRle) (by simpa [caps_15_w15_2] using hcap_ne) s hs)
    chain_15_P_m1_r0_ok

def B_mid2_fifteen_W_P : ℚ := 419

def chain_15_P_m2_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 821250 / 817,
  Dcell := 365,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000],
    B' := 48291 / 100,
    cert := { m := 965, r := 41 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 3003200000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 29 / 2000, 53 / 2000, 71 / 2000, 91 / 2000, 113 / 2000, 147 / 2000, 9 / 112, 5 / 48],
        ds := [347 / 5000000, 661 / 2000000, 4409 / 10000000, 17997 / 10000000, 23997 / 10000000, 32069 / 10000000, 42759 / 10000000, 14253 / 2500000, 76017 / 10000000, 175719 / 10000000],
        B' := 473,
        cert := { m := 946, r := 0, t := 1 }
      },
      closures := [
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 10), .pdd (402) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 8), .pdd (1670) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1170) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 7), .pdd (5800) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (3560) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (2500) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 7), .pdd (11600) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 8), .pdd (7100) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (36100) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (17800) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 800310000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 19 / 1000, 29 / 1000, 11 / 250, 113 / 2000, 1 / 16, 147 / 2000, 167 / 2000, 5 / 48],
        ds := [347 / 5000000, 661 / 2000000, 5219 / 5000000, 9541 / 5000000, 25443 / 10000000, 1357 / 400000, 22617 / 5000000, 60313 / 10000000, 40209 / 5000000, 77561 / 5000000],
        B' := 4649 / 10,
        cert := { m := 929, r := 4 / 5, t := 6 }
      },
      closures := [
        ((3, 11), .pdd (184) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 9), .pdd (662) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (501) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 8), .pdd (1770) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1190) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 7), .pdd (6040) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (3490) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (2340) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 6), .pdd (32600) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 7), .pdd (14800) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 8), .pdd (8560) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((9, 5), .pdd (439000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((9, 6), .pdd (129000) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 271980000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 1 / 50, 17 / 500, 11 / 250, 113 / 2000, 147 / 2000, 147 / 2000, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 661 / 2000000, 5999 / 5000000, 20749 / 10000000, 13833 / 5000000, 4611 / 1250000, 1537 / 312500, 65579 / 10000000, 5837 / 625000, 124523 / 10000000],
        B' := 11531 / 25,
        cert := { m := 922, r := 12 / 25, t := 4 }
      },
      closures := [
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 9), .pdd (726) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (532) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((7, 6), .pdd (35100) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 7), .pdd (14900) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 8), .pdd (8200) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((9, 5), .pdd (483000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((9, 6), .pdd (129000) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 166990000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 21 / 2000, 1 / 50, 17 / 500, 11 / 250, 113 / 2000, 147 / 2000, 77 / 1000, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 743 / 2000000, 2897 / 2500000, 10731 / 5000000, 3577 / 1250000, 7631 / 2000000, 25437 / 5000000, 67833 / 10000000, 22611 / 2500000, 120593 / 10000000],
        B' := 11496 / 25,
        cert := { m := 919, r := 17 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((8, 5), .pdd (437000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (112000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (46200) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 138520000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 11 / 1000, 41 / 2000, 17 / 500, 89 / 2000, 113 / 2000, 147 / 2000, 2 / 25, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 829 / 2000000, 187 / 156250, 1071 / 500000, 28561 / 10000000, 19041 / 5000000, 6347 / 1250000, 33851 / 5000000, 9027 / 1000000, 3009 / 250000],
        B' := 11472 / 25,
        cert := { m := 917, r := 19 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 10), .pdd (321) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 7), .pdd (5810) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (3090) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1940) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((8, 5), .pdd (433000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (109000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (44500) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 121840000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 23 / 2000, 21 / 1000, 17 / 500, 23 / 500, 113 / 2000, 147 / 2000, 163 / 2000, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 919 / 2000000, 3087 / 2500000, 10689 / 5000000, 3563 / 1250000, 19003 / 5000000, 2027 / 400000, 67567 / 10000000, 9009 / 1000000, 3003 / 250000],
        B' := 22899 / 50,
        cert := { m := 915, r := 24 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 10), .pdd (324) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 7), .pdd (5750) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (3040) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1900) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((8, 5), .pdd (440000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (110000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (44400) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 108030000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 3 / 250, 43 / 2000, 17 / 500, 47 / 1000, 113 / 2000, 147 / 2000, 167 / 2000, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 1013 / 2000000, 1591 / 1250000, 10667 / 5000000, 14223 / 5000000, 4741 / 1250000, 50571 / 10000000, 67429 / 10000000, 44953 / 5000000, 959 / 80000],
        B' := 45713 / 100,
        cert := { m := 914, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 10), .pdd (326) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 7), .pdd (5790) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (3050) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1900) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((8, 5), .pdd (438000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (108000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (43400) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 96444000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 80, 9 / 400, 17 / 500, 97 / 2000, 23 / 400, 147 / 2000, 171 / 2000, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 1111 / 2000000, 6999 / 5000000, 21243 / 10000000, 1133 / 400000, 37767 / 10000000, 50357 / 10000000, 67143 / 10000000, 3581 / 400000, 119367 / 10000000],
        B' := 22797 / 50,
        cert := { m := 911, r := 22 / 25, t := 6 }
      },
      closures := [
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 10), .pdd (320) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 7), .pdd (5720) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (2990) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1850) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 6), .pdd (32300) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (12900) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (6740) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (4170) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 5), .pdd (435000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (106000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (42300) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 82376000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 13 / 1000, 23 / 1000, 17 / 500, 1 / 20, 59 / 1000, 147 / 2000, 11 / 125, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 379 / 625000, 7199 / 5000000, 21197 / 10000000, 28263 / 10000000, 7537 / 2000000, 50247 / 10000000, 16749 / 2500000, 5583 / 625000, 23821 / 2000000],
        B' := 45519 / 100,
        cert := { m := 910, r := 19 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 10), .pdd (326) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 7), .pdd (5760) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (2990) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1840) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 6), .pdd (32800) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (12900) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (6720) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (4140) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 5), .pdd (436000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (105000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (41400) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 74497000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 27 / 2000, 3 / 125, 69 / 2000, 51 / 1000, 121 / 2000, 147 / 2000, 179 / 2000, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 3297 / 5000000, 3937 / 2500000, 211 / 100000, 14067 / 5000000, 4689 / 1250000, 50017 / 10000000, 6669 / 1000000, 88921 / 10000000, 59281 / 5000000],
        B' := 45413 / 100,
        cert := { m := 908, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 10), .pdd (320) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 8), .pdd (1690) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 9), .pdd (1040) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 7), .pdd (5770) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (2980) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1830) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 6), .pdd (32500) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (12700) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (6590) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (4040) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 5), .pdd (438000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (105000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (41000) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 64677000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 49 / 2000, 9 / 250, 21 / 400, 1 / 16, 147 / 2000, 23 / 250, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 3857 / 5000000, 7799 / 5000000, 21051 / 10000000, 7017 / 2500000, 1497 / 400000, 499 / 100000, 33267 / 5000000, 11089 / 1250000, 118283 / 10000000],
        B' := 9063 / 20,
        cert := { m := 906, r := 3 / 10, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 10), .pdd (325) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 8), .pdd (1670) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 9), .pdd (1020) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (716) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 7), .pdd (5790) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (2970) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1810) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 6), .pdd (32300) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (12600) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (6450) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (3940) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 5), .pdd (437000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (103000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (40100) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 56741000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 29 / 2000, 51 / 2000, 37 / 1000, 27 / 500, 8 / 125, 147 / 2000, 189 / 2000, 97 / 1000, 5 / 48],
        ds := [809 / 10000000, 7599 / 10000000, 15781 / 10000000, 10521 / 5000000, 3507 / 1250000, 1169 / 312500, 24939 / 5000000, 8313 / 1250000, 2771 / 312500, 11823 / 1000000],
        B' := 9041 / 20,
        cert := { m := 904, r := 1 / 10, t := 2 }
      },
      closures := [
        ((1, 14), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 10), .pdd (323) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 8), .pdd (1680) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 9), .pdd (1020) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (713) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 7), .pdd (5790) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (2950) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1790) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 6), .pdd (32600) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (12500) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (6400) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (3890) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 5), .pdd (434000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (101000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (39000) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 48990000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 29 / 2000, 53 / 2000, 77 / 2000, 7 / 125, 33 / 500, 147 / 2000, 97 / 1000, 97 / 1000, 5 / 48],
        ds := [999 / 10000000, 7409 / 10000000, 15781 / 10000000, 10521 / 5000000, 3507 / 1250000, 1169 / 312500, 24939 / 5000000, 8313 / 1250000, 2771 / 312500, 11823 / 1000000],
        B' := 9013 / 20,
        cert := { m := 901, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 10), .pdd (322) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 8), .pdd (1664) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 9), .pdd (1010) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (701) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 7), .pdd (5740) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (2910) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1760) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 6), .pdd (32600) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (12400) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (6300) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (3810) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 5), .pdd (436000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (100000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (38300) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 40690000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 29 / 2000, 53 / 2000, 1 / 25, 227 / 4000, 137 / 2000, 147 / 2000, 97 / 1000, 97 / 1000, 53 / 500],
        ds := [1209 / 10000000, 7199 / 10000000, 16353 / 10000000, 5451 / 2500000, 1817 / 625000, 38763 / 10000000, 12921 / 2500000, 4307 / 625000, 91883 / 10000000, 122511 / 10000000],
        B' := 4473 / 10,
        cert := { m := 894, r := 3 / 5, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 8), .pdd (1680) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 9), .pdd (1010) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (698) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 7), .pdd (6010) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (3020) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1810) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 6), .pdd (32700) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (12300) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (6190) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (3720) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((10, 4), .pdd (33000000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((10, 5), .pdd (2660000) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 26032000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 53 / 2000, 11 / 250, 227 / 4000, 279 / 4000, 149 / 2000, 97 / 1000, 97 / 1000, 231 / 2000],
        ds := [1439 / 10000000, 6969 / 10000000, 18891 / 10000000, 6297 / 2500000, 6717 / 2000000, 2239 / 500000, 59707 / 10000000, 7961 / 1000000, 106147 / 10000000, 78617 / 5000000],
        B' := 43679 / 100,
        cert := { m := 873, r := 29 / 50, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 8), .pdd (1700) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 9), .pdd (1000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (686) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 6), .pdd (38200) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (14000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (6900) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (4080) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 5), .pdd (435000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 6), .pdd (94900) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 7), .pdd (34800) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 8), .pdd (17100) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((10, 4), .pdd (32720000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((10, 5), .pdd (2490000) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 6411200000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 3 / 200, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 97 / 1000, 59 / 500, 53 / 400],
        ds := [1439 / 10000000, 7559 / 10000000, 3213 / 1250000, 1071 / 312500, 45697 / 10000000, 6093 / 1000000, 81241 / 10000000, 54161 / 5000000, 14443 / 1000000, 96287 / 5000000],
        B' := 837 / 2,
        cert := { m := 837, r := 0, t := 1 }
      },
      closures := [
        ((2, 11), .pdd (159 / 2) { m := 873, r := 1 / 2, t := 2 } 437 1 2 10),
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 9), .pdd (244) { m := 873, r := 0, t := 1 } 437 0 0 1),
        ((3, 10), .pdd (178) { m := 873, r := 0, t := 1 } 437 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 7), .pdd (1550) { m := 873, r := 0, t := 1 } 437 0 0 1),
        ((4, 8), .pdd (856) { m := 873, r := 0, t := 1 } 437 0 0 1),
        ((4, 9), .pdd (550) { m := 873, r := 0, t := 1 } 437 0 0 1),
        ((4, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((7, 5), .pdd (100000) { m := 873, r := 0, t := 1 } 437 0 0 1),
        ((7, 6), .pdd (27800) { m := 873, r := 0, t := 1 } 437 0 0 1),
        ((7, 7), .pdd (12000) { m := 873, r := 0, t := 1 } 437 0 0 1),
        ((7, 8), .pdd (6590) { m := 873, r := 0, t := 1 } 437 0 0 1),
        ((9, 4), .pdd (2420000) { m := 873, r := 0, t := 1 } 437 0 0 1),
        ((9, 5), .pdd (276000) { m := 873, r := 0, t := 1 } 437 0 0 1),
        ((9, 6), .pdd (76600) { m := 873, r := 0, t := 1 } 437 0 0 1),
        ((10, 4), .pdd (4180000) { m := 873, r := 0, t := 1 } 437 0 0 1),
        ((10, 5), .pdd (477000) { m := 873, r := 0, t := 1 } 437 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_m2_i0_r4_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_mid2_fifteen_W_P (some B_mid1_fifteen_W_P) caps_15_w15_2 chain_15_P_m2_i0_r4 = true := by
  decide +kernel

def chain_15_P_m2_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 49275000 / 2509,
  Dcell := 5475,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000],
    B' := 4749 / 10,
    cert := { m := 949, r := 4 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 791570000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 19 / 1000, 7 / 250, 21 / 500, 53 / 1000, 23 / 400, 147 / 2000, 9 / 112],
        ds := [347 / 5000000, 661 / 2000000, 5219 / 5000000, 8459 / 5000000, 5883 / 2500000, 31377 / 10000000, 10459 / 2500000, 27891 / 5000000, 74377 / 10000000],
        B' := 22989 / 50,
        cert := { m := 919, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 11), .pdd (182) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 9), .pdd (659) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (521) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 8), .pdd (1670) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1220) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 7), .pdd (5800) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (3470) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (2530) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 6), .pdd (32600) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 7), .pdd (15200) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 8), .pdd (9130) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (52400) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (24500) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 105480000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 3 / 250, 43 / 2000, 17 / 500, 11 / 250, 113 / 2000, 147 / 2000, 153 / 2000, 97 / 1000],
        ds := [347 / 5000000, 1013 / 2000000, 1591 / 1250000, 22357 / 10000000, 2981 / 1000000, 39747 / 10000000, 52997 / 10000000, 70663 / 10000000, 28451 / 2000000],
        B' := 11026 / 25,
        cert := { m := 882, r := 2 / 25, t := 2 }
      },
      closures := [
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 10), .pdd (324) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 9), .pdd (904) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (674) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 8), .pdd (2990) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (2020) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 7), .pdd (10800) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (5880) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (3980) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 6), .pdd (43100) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 7), .pdd (17800) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 8), .pdd (9690) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 5), .pdd (440000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (113000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (46700) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((9, 5), .pdd (617000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((9, 6), .pdd (159000) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 8671600000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 59 / 2000, 11 / 250, 227 / 4000, 279 / 4000, 21 / 250, 97 / 1000, 1 / 10],
        ds := [1439 / 10000000, 6969 / 10000000, 2513 / 1250000, 13403 / 5000000, 17871 / 5000000, 47657 / 10000000, 63543 / 10000000, 21181 / 2500000, 56483 / 5000000],
        B' := 42467 / 100,
        cert := { m := 849, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 9), .pdd (2007 / 5) { m := 882, r := 2 / 25, t := 2 } 442 64 15 1000),
        ((3, 10), .pdd (293) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 8), .pdd (1230) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((4, 9), .pdd (811) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((4, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 7), .pdd (4790) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((5, 8), .pdd (2530) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((5, 9), .pdd (1670) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 6), .pdd (23800) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((6, 7), .pdd (9450) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((6, 8), .pdd (4990) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((6, 9), .pdd (3300) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((7, 5), .pdd (179000) { m := 882, r := 0, t := 1 } 442 1 9 10),
        ((7, 6), .pdd (44000) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((7, 7), .pdd (17500) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((7, 8), .pdd (9230) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((8, 5), .pdd (335000) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((8, 6), .pdd (82400) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((8, 7), .pdd (32700) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((9, 4), .pdd (8880000) { m := 882, r := 0, t := 1 } 442 16 6 100),
        ((9, 5), .pdd (829000) { m := 882, r := 0, t := 1 } 442 0 0 1),
        ((9, 6), .pdd (204000) { m := 882, r := 0, t := 1 } 442 0 0 1)
      ]
    },
    {
      lamPrev := 977940000000000000000000000,
      nextRow := {
        Rs := [1 / 100, 43 / 2000, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500],
        ds := [3999 / 10000000, 1811 / 1250000, 26397 / 10000000, 4401 / 1250000, 9743 / 2000000, 65469 / 10000000, 21823 / 2500000, 11639 / 1000000, 158941 / 10000000],
        B' := 1977 / 5,
        cert := { m := 790, r := 4 / 5, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 10), .pdd (168 / 5) { m := 849, r := 3 / 10, t := 2 } 425 1 33 100),
        ((2, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 9), .pdd (929 / 10) { m := 849, r := 0, t := 1 } 425 0 0 1),
        ((3, 10), .pdd (393 / 5) { m := 849, r := 0, t := 1 } 425 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 7), .pdd (386) { m := 849, r := 0, t := 1 } 425 0 0 1),
        ((4, 8), .pdd (262) { m := 849, r := 0, t := 1 } 425 0 0 1),
        ((4, 9), .pdd (209) { m := 849, r := 0, t := 1 } 425 0 0 1),
        ((4, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((8, 4), .pdd (95600) { m := 849, r := 0, t := 1 } 425 0 0 1),
        ((8, 5), .pdd (21700) { m := 849, r := 0, t := 1 } 425 0 0 1),
        ((8, 6), .pdd (9070) { m := 849, r := 0, t := 1 } 425 0 0 1),
        ((8, 7), .pdd (5140) { m := 849, r := 0, t := 1 } 425 0 0 1),
        ((9, 4), .pdd (152000) { m := 849, r := 0, t := 1 } 425 0 0 1),
        ((9, 5), .pdd (34400) { m := 849, r := 0, t := 1 } 425 0 0 1),
        ((9, 6), .pdd (14400) { m := 849, r := 0, t := 1 } 425 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_m2_i0_r5_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_mid2_fifteen_W_P (some B_mid1_fifteen_W_P) caps_15_w15_2 chain_15_P_m2_i0_r5 = true := by
  decide +kernel

def chain_15_P_m2_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 132172200 / 383,
  Dcell := 73429,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000],
    B' := 462,
    cert := { m := 924, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 108320000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 3 / 250, 21 / 1000, 17 / 500, 11 / 250, 113 / 2000, 147 / 2000, 147 / 2000],
        ds := [347 / 5000000, 1013 / 2000000, 5939 / 5000000, 10289 / 5000000, 13719 / 5000000, 7317 / 2000000, 48781 / 10000000, 32521 / 5000000],
        B' := 43427 / 100,
        cert := { m := 868, r := 27 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 10), .pdd (326) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 9), .pdd (885) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (661) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 8), .pdd (2920) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1980) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 7), .pdd (9780) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (5740) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (3900) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 6), .pdd (34800) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 7), .pdd (16100) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 8), .pdd (9460) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (102000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (47300) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 2683400000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 39 / 2000, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 97 / 1000],
        ds := [2889 / 10000000, 6159 / 5000000, 26061 / 10000000, 34749 / 10000000, 11583 / 2500000, 3861 / 625000, 1287 / 156250, 858 / 78125],
        B' := 39137 / 100,
        cert := { m := 782, r := 37 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 11), .pdd (312 / 5) { m := 868, r := 0, t := 1 } 435 2 36 100),
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 9), .pdd (216) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((3, 10), .pdd (167) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 7), .pdd (1100) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((4, 8), .pdd (689) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((4, 9), .pdd (488) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((4, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 7), .pdd (2330) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((5, 8), .pdd (1450) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((5, 9), .pdd (1030) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 6), .pdd (9080) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((6, 7), .pdd (4600) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((6, 8), .pdd (2860) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((6, 9), .pdd (2030) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((7, 5), .pdd (53300) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((7, 6), .pdd (16800) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((7, 7), .pdd (8500) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((7, 8), .pdd (5300) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((8, 5), .pdd (99900) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((8, 6), .pdd (31400) { m := 868, r := 0, t := 1 } 435 0 0 1),
        ((8, 7), .pdd (15900) { m := 868, r := 0, t := 1 } 435 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_m2_i0_r6_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_mid2_fifteen_W_P (some B_mid1_fifteen_W_P) caps_15_w15_2 chain_15_P_m2_i0_r6 = true := by
  decide +kernel

def chain_15_P_m2_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 885067500 / 121,
  Dcell := 1180090,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000],
    B' := 1787 / 4,
    cert := { m := 893, r := 1 / 2, t := 4 }
  },
  steps := [
    {
      lamPrev := 10745000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 53 / 2000, 11 / 250, 227 / 4000, 279 / 4000, 147 / 2000],
        ds := [1439 / 10000000, 6969 / 10000000, 9839 / 5000000, 14501 / 5000000, 3867 / 1000000, 1289 / 250000, 68747 / 10000000],
        B' := 39747 / 100,
        cert := { m := 794, r := 47 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 10), .pdd (462) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 8), .pdd (1910) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 9), .pdd (1190) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 7), .pdd (7440) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (3930) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (2460) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 6), .pdd (36600) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (14700) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (7750) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (4850) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 6), .pdd (93800) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 7), .pdd (37700) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 8), .pdd (19900) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_m2_i0_r7_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_mid2_fifteen_W_P (some B_mid1_fifteen_W_P) caps_15_w15_2 chain_15_P_m2_i0_r7 = true := by
  decide +kernel

def chain_15_P_m2_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 244469385000 / 1093,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000],
    B' := 21533 / 50,
    cert := { m := 861, r := 8 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 946410000000000000000000000,
      nextRow := {
        Rs := [1 / 100, 1 / 50, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000],
        ds := [3999 / 10000000, 5999 / 5000000, 343 / 125000, 36587 / 10000000, 48783 / 10000000, 65773 / 10000000],
        B' := 18311 / 50,
        cert := { m := 732, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 9), .pdd (185) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((3, 10), .pdd (145) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 7), .pdd (890) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((4, 8), .pdd (574) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((4, 9), .pdd (417) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((4, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 7), .pdd (1880) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((5, 8), .pdd (1210) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((5, 9), .pdd (878) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((6, 6), .pdd (6970) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((6, 7), .pdd (3710) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((6, 8), .pdd (2390) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((6, 9), .pdd (1730) { m := 861, r := 0, t := 1 } 431 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_m2_i0_r8_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_mid2_fifteen_W_P (some B_mid1_fifteen_W_P) caps_15_w15_2 chain_15_P_m2_i0_r8 = true := by
  decide +kernel

def chain_15_P_m2_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 14416259765625 / 34,
  Dcell := 38443359375,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000],
    B' := 44201 / 100,
    cert := { m := 884, r := 1 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 3209800000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 17 / 1000, 67 / 2000, 11 / 250, 227 / 4000],
        ds := [1959 / 10000000, 9599 / 10000000, 2823 / 1000000, 37641 / 10000000, 51377 / 10000000],
        B' := 9784 / 25,
        cert := { m := 782, r := 18 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 11), .pdd (134) { m := 884, r := 0, t := 1 } 443 8 1237 10000),
        ((2, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 9), .pdd (499) { m := 884, r := 0, t := 1 } 443 1 9 10),
        ((3, 10), .pdd (351) { m := 884, r := 0, t := 1 } 443 0 0 1),
        ((3, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 8), .pdd (1830) { m := 884, r := 0, t := 1 } 443 0 0 1),
        ((4, 9), .pdd (1150) { m := 884, r := 0, t := 1 } 443 0 0 1),
        ((4, 10), .dmax { m := 838, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 838, r := 0, t := 1 }),
        ((5, 7), .pdd (7040) { m := 884, r := 0, t := 1 } 443 0 0 1),
        ((5, 8), .pdd (3760) { m := 884, r := 0, t := 1 } 443 0 0 1),
        ((5, 9), .pdd (2370) { m := 884, r := 0, t := 1 } 443 0 0 1),
        ((5, 10), .dmax { m := 838, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_P_m2_i0_r9_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_mid2_fifteen_W_P (some B_mid1_fifteen_W_P) caps_15_w15_2 chain_15_P_m2_i0_r9 = true := by
  decide +kernel

private def Wlo_15_P_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_15_P_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 15 / 2

private def capsOf_15_P_m2 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_15_w15_2

private def chainOf_15_P_m2 (iv : Fin 1) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_15_P_m2_i0_r4
  | _, 1 => chain_15_P_m2_i0_r5
  | _, 2 => chain_15_P_m2_i0_r6
  | _, 3 => chain_15_P_m2_i0_r7
  | _, 4 => chain_15_P_m2_i0_r8
  | _, _ => chain_15_P_m2_i0_r9

private def ivList_15_P_m2 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_fifteen_W_P_m2
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 15 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fifteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 15 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_fifteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 720720 B_tgt_fifteen_W_P primes_fifteen_W_P
    397 16 47 1000 modulus_fifteen_W_P primes_fifteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_fifteen_W_P.toFinset, q) = NQ_fifteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 720720) (hpc.2.2.1.trans mod_fifteen_W_P_eq.symm)
  have hdvd : 720720 * NQ_fifteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_15_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 15) (M := 128)
    (by omega) hprev v hv hprim
    (D := 720720) (N_Q := NQ_fifteen_W_P) (Q := primes_fifteen_W_P.toFinset) (facs := facsBase15)
    (tab := GcdShiftGen.dmaxTable 15) (Mn := StagedCells.sharpM_15)
    (B_mid := B_mid2_fifteen_W_P) (B_prior := (some B_mid1_fifteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_15_ok hdvd GcdShiftGen.checkDmaxTable_15_ok sharpM_15_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_fifteen_W_P_m1 hprev hprime_divs v hv hprim)
    ivList_15_P_m2 Wlo_15_P_m2 Whi_15_P_m2 capsOf_15_P_m2 (fun _ => Fin 6) chainOf_15_P_m2
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_15_P_m2], by norm_num [Wlo_15_P_m2]; linarith, by norm_num [Whi_15_P_m2]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 15 := by
      have h := rieszDelta_fifteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 15) (r_hi := 9) (by omega) hδ
      scCap15 38443359375 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap15 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap15 r a ≤ (chainOf_15_P_m2 iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap15 4 a ≤ 365 := scCap15_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap15 5 a ≤ 5475 := scCap15_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap15 6 a ≤ 73429 := scCap15_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap15 7 a ≤ 1180090 := scCap15_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap15 8 a ≤ 27163265 := scCap15_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap15 9 a ≤ 38443359375 := scCap15_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_15_P_m2 iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 15) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_15_P_m2 iv ⟨5, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_15_P_m2 iv ⟨5, by omega⟩).Dcell = 38443359375 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_15_P_m2 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_15_P_m2_i0_r4 from rfl]; dsimp only [chain_15_P_m2_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (1634 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P_m2 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_15_P_m2_i0_r5 from rfl]; dsimp only [chain_15_P_m2_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (2509 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P_m2 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_15_P_m2_i0_r6 from rfl]; dsimp only [chain_15_P_m2_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (383 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P_m2 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_15_P_m2_i0_r7 from rfl]; dsimp only [chain_15_P_m2_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (726 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P_m2 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_15_P_m2_i0_r8 from rfl]; dsimp only [chain_15_P_m2_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (1093 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P_m2 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_15_P_m2_i0_r9 from rfl]; dsimp only [chain_15_P_m2_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (408 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_15_w15_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_15_P_m2, caps_15_w15_2] using hRle) (by simpa [capsOf_15_P_m2, caps_15_w15_2] using hcap_ne) s hs
      simpa [Whi_15_P_m2] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_15_P_m2_i0_r4_ok
      · exact chain_15_P_m2_i0_r5_ok
      · exact chain_15_P_m2_i0_r6_ok
      · exact chain_15_P_m2_i0_r7_ok
      · exact chain_15_P_m2_i0_r8_ok
      · exact chain_15_P_m2_i0_r9_ok

def B_mid3_fifteen_W_P : ℚ := 401

def chain_15_P_m3_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 821250 / 817,
  Dcell := 365,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000],
    B' := 48291 / 100,
    cert := { m := 965, r := 41 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 3003200000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 112, 31 / 2000, 53 / 2000, 39 / 1000, 101 / 2000, 113 / 2000, 147 / 2000, 9 / 112, 5 / 48],
        ds := [347 / 5000000, 1247 / 5000000, 321 / 500000, 2243 / 1250000, 11963 / 5000000, 15951 / 5000000, 42537 / 10000000, 56717 / 10000000, 75623 / 10000000, 175719 / 10000000],
        B' := 47249 / 100,
        cert := { m := 944, r := 49 / 50, t := 6 }
      },
      closures := [
        ((3, 11), .pdd (67 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 10), .pdd (247 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 11), .pdd (28) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 8), .pdd (407 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 9), .pdd (219 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 10), .pdd (241 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 7), .pdd (759 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 8), .pdd (821 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 9), .pdd (177 / 2) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 7), .pdd (188) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 8), .pdd (204) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 6), .pdd (270) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 7), .pdd (290) { m := 838, r := 0, t := 1 } 419 0 0 1)
      ]
    },
    {
      lamPrev := 748070000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 112, 1 / 50, 4 / 125, 11 / 250, 113 / 2000, 143 / 2000, 147 / 2000, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 1247 / 5000000, 12809 / 10000000, 20749 / 10000000, 13833 / 5000000, 4611 / 1250000, 1537 / 312500, 65579 / 10000000, 5837 / 625000, 124523 / 10000000],
        B' := 23143 / 50,
        cert := { m := 925, r := 18 / 25, t := 6 }
      },
      closures := [
        ((3, 11), .pdd (143 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 9), .pdd (259 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 10), .pdd (273 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((5, 8), .pdd (52) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 9), .pdd (266 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 10), .pdd (563 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 7), .pdd (101) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 8), .pdd (102) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 9), .pdd (105) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 6), .pdd (180) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 7), .pdd (178) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 8), .pdd (180) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((9, 5), .pdd (672) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((9, 6), .pdd (621) { m := 838, r := 0, t := 1 } 419 0 0 1)
      ]
    },
    {
      lamPrev := 207280000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 1 / 50, 17 / 500, 93 / 2000, 113 / 2000, 147 / 2000, 87 / 1000, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 661 / 2000000, 5999 / 5000000, 10731 / 5000000, 3577 / 1250000, 7631 / 2000000, 25437 / 5000000, 67833 / 10000000, 22611 / 2500000, 120593 / 10000000],
        B' := 23023 / 50,
        cert := { m := 920, r := 23 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 9), .pdd (173 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 10), .pdd (176 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((5, 7), .pdd (377 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 8), .pdd (719 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 9), .pdd (703 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 10), .pdd (143 / 2) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 6), .pdd (296) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 7), .pdd (269) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 8), .pdd (257) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 5), .pdd (657) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 6), .pdd (542) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 7), .pdd (493) { m := 838, r := 0, t := 1 } 419 0 0 1)
      ]
    },
    {
      lamPrev := 150380000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 11 / 500, 17 / 500, 99 / 2000, 121 / 2000, 147 / 2000, 37 / 400, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 661 / 2000000, 7679 / 5000000, 21289 / 10000000, 14193 / 5000000, 37849 / 10000000, 25233 / 5000000, 8411 / 1250000, 44859 / 5000000, 14953 / 1250000],
        B' := 45903 / 100,
        cert := { m := 918, r := 3 / 50, t := 2 }
      },
      closures := [
        ((3, 10), .pdd (18) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 11), .pdd (189 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((5, 7), .pdd (381 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 8), .pdd (358 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 9), .pdd (346 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 10), .pdd (697 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 6), .pdd (179) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 7), .pdd (160) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 8), .pdd (150) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 9), .pdd (145) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 5), .pdd (655) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 6), .pdd (525) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 7), .pdd (469) { m := 838, r := 0, t := 1 } 419 0 0 1)
      ]
    },
    {
      lamPrev := 124310000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 23 / 1000, 69 / 2000, 13 / 250, 63 / 1000, 147 / 2000, 12 / 125, 97 / 1000, 107 / 1000],
        ds := [347 / 5000000, 661 / 2000000, 263 / 156250, 22443 / 10000000, 7481 / 2500000, 39899 / 10000000, 53199 / 10000000, 17733 / 2500000, 94577 / 10000000, 126103 / 10000000],
        B' := 45557 / 100,
        cert := { m := 911, r := 7 / 50, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (18) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 11), .pdd (189 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 8), .pdd (41) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 9), .pdd (393 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 10), .pdd (197 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((5, 7), .pdd (7507 / 100) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 8), .pdd (699 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 9), .pdd (671 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 10), .pdd (673 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 6), .pdd (179) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 7), .pdd (157) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 8), .pdd (147) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 9), .pdd (141) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 5), .pdd (652) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 6), .pdd (514) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 7), .pdd (454) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((10, 4), .pdd (5635) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((10, 5), .pdd (3400) { m := 838, r := 0, t := 1 } 419 0 0 1)
      ]
    },
    {
      lamPrev := 78399000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 13 / 500, 77 / 2000, 227 / 4000, 69 / 1000, 147 / 2000, 97 / 1000, 97 / 1000, 233 / 2000],
        ds := [347 / 5000000, 661 / 2000000, 19117 / 10000000, 2549 / 1000000, 33987 / 10000000, 45317 / 10000000, 60423 / 10000000, 20141 / 2500000, 107419 / 10000000, 166513 / 10000000],
        B' := 2234 / 5,
        cert := { m := 893, r := 3 / 5, t := 4 }
      },
      closures := [
        ((3, 10), .pdd (179 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 11), .pdd (37 / 2) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 8), .pdd (409 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 9), .pdd (193 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 10), .pdd (191 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((5, 7), .pdd (383 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 8), .pdd (349 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 9), .pdd (659 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 10), .pdd (651 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 6), .pdd (180) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 7), .pdd (155) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 8), .pdd (141) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 9), .pdd (133) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 5), .pdd (807) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 6), .pdd (611) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 7), .pdd (524) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((10, 4), .pdd (5660) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((10, 5), .pdd (3220) { m := 838, r := 0, t := 1 } 419 0 0 1)
      ]
    },
    {
      lamPrev := 24352000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 53 / 2000, 11 / 250, 227 / 4000, 279 / 4000, 21 / 250, 97 / 1000, 219 / 2000, 53 / 400],
        ds := [347 / 5000000, 3857 / 5000000, 9839 / 5000000, 16291 / 5000000, 43443 / 10000000, 2317 / 400000, 38617 / 5000000, 102979 / 10000000, 68653 / 5000000, 222617 / 10000000],
        B' := 427,
        cert := { m := 854, r := 0, t := 1 }
      },
      closures := [
        ((2, 12), .pdd (107 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((2, 13), .dmax { m := 802, r := 0, t := 1 }),
        ((3, 10), .pdd (119 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 11), .pdd (24) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 8), .pdd (249 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 9), .pdd (45) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 10), .pdd (43) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((6, 6), .pdd (294) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 7), .pdd (234) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 8), .pdd (202) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 9), .pdd (183) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 5), .pdd (796) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 6), .pdd (544) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 7), .pdd (434) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 8), .pdd (374) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((9, 4), .pdd (5690) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((9, 5), .pdd (2770) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((9, 6), .pdd (1900) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((10, 4), .pdd (7770) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((10, 5), .pdd (3790) { m := 838, r := 0, t := 1 } 419 0 0 1)
      ]
    },
    {
      lamPrev := 1738300000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 1 / 50, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500, 273 / 2000],
        ds := [1439 / 10000000, 7279 / 5000000, 169 / 62500, 18027 / 5000000, 48073 / 10000000, 32049 / 5000000, 10683 / 1250000, 113953 / 10000000, 75969 / 5000000, 40517 / 2000000],
        B' := 20527 / 50,
        cert := { m := 821, r := 2 / 25, t := 2 }
      },
      closures := [
        ((1, 14), .dmax { m := 802, r := 0, t := 1 }),
        ((2, 11), .pdd (159 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((2, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 802, r := 0, t := 1 }),
        ((3, 9), .pdd (421 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 10), .pdd (373 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 7), .pdd (152) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 8), .pdd (116) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 9), .pdd (949 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 10), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((8, 4), .pdd (16000) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 5), .pdd (5510) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 6), .pdd (2990) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 7), .pdd (2020) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((9, 4), .pdd (25400) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((9, 5), .pdd (8760) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((9, 6), .pdd (4750) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((10, 3), .pdd (303000) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((10, 4), .pdd (39600) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((10, 5), .pdd (13600) { m := 838, r := 0, t := 1 } 419 0 0 1)
      ]
    },
    {
      lamPrev := 193490000000000000000000000,
      nextRow := {
        Rs := [1 / 100, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500, 279 / 2000],
        ds := [3999 / 10000000, 2031 / 1250000, 24637 / 10000000, 4401 / 1250000, 9743 / 2000000, 65469 / 10000000, 21823 / 2500000, 11639 / 1000000, 158941 / 10000000, 221427 / 10000000],
        B' := 8027 / 20,
        cert := { m := 802, r := 7 / 10, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 802, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 802, r := 0, t := 1 }),
        ((2, 10), .pdd (111 / 10) { m := 821, r := 0, t := 1 } 411 0 0 1),
        ((2, 11), .pdd (109 / 10) { m := 821, r := 0, t := 1 } 411 0 0 1),
        ((2, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 802, r := 0, t := 1 }),
        ((10, 3), .pdd (45600) { m := 821, r := 0, t := 1 } 411 0 0 1),
        ((10, 4), .pdd (11800) { m := 821, r := 0, t := 1 } 411 0 0 1),
        ((10, 5), .pdd (5600) { m := 821, r := 0, t := 1 } 411 0 0 1)
      ]
    },
    {
      lamPrev := 56789000000000000000000000,
      nextRow := {
        Rs := [9 / 800, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500, 279 / 2000],
        ds := [253 / 500000, 759 / 500000, 2463 / 1000000, 11 / 3125, 4871 / 1000000, 3273 / 500000, 8729 / 1000000, 11639 / 1000000, 7947 / 500000, 11071 / 500000],
        B' := 4001 / 10,
        cert := { m := 800, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (239 / 100) { m := 802, r := 0, t := 1 } 402 0 0 1),
        ((1, 13), .dmax { m := 802, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 802, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_P_m3_i0_r4_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_mid3_fifteen_W_P (some B_mid2_fifteen_W_P) caps_15_w15_2 chain_15_P_m3_i0_r4 = true := by
  decide +kernel

def chain_15_P_m3_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 49275000 / 2509,
  Dcell := 5475,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000],
    B' := 4749 / 10,
    cert := { m := 949, r := 4 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 791570000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 112, 1 / 50, 61 / 2000, 11 / 250, 113 / 2000, 13 / 200, 147 / 2000, 179 / 2000],
        ds := [347 / 5000000, 1247 / 5000000, 12809 / 10000000, 20749 / 10000000, 13833 / 5000000, 4611 / 1250000, 1537 / 312500, 65579 / 10000000, 104309 / 10000000],
        B' := 45143 / 100,
        cert := { m := 902, r := 43 / 50, t := 6 }
      },
      closures := [
        ((3, 11), .pdd (139 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 9), .pdd (257 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 10), .pdd (57 / 2) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((5, 8), .pdd (221 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 9), .pdd (99 / 2) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 10), .pdd (274 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 7), .pdd (413 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 8), .pdd (87) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 9), .pdd (487 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 6), .pdd (180) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 7), .pdd (184) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 8), .pdd (194) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 6), .pdd (392) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 7), .pdd (400) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((9, 5), .pdd (654) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((9, 6), .pdd (632) { m := 838, r := 0, t := 1 } 419 0 0 1)
      ]
    },
    {
      lamPrev := 34664000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 13 / 1000, 53 / 2000, 21 / 500, 227 / 4000, 279 / 4000, 19 / 250, 97 / 1000, 97 / 1000],
        ds := [347 / 5000000, 379 / 625000, 759 / 400000, 25301 / 10000000, 6747 / 2000000, 44981 / 10000000, 2399 / 400000, 79967 / 10000000, 106623 / 10000000],
        B' := 21711 / 50,
        cert := { m := 868, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (53 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((2, 13), .dmax { m := 802, r := 0, t := 1 }),
        ((3, 10), .pdd (43 / 2) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 11), .pdd (109 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 8), .pdd (41) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 9), .pdd (409 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 10), .pdd (413 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((5, 7), .pdd (869 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 8), .pdd (79) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 9), .pdd (789 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 10), .pdd (797 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 6), .pdd (204) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 7), .pdd (172) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 8), .pdd (156) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 9), .pdd (156) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 5), .pdd (657) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 6), .pdd (483) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 7), .pdd (405) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 8), .pdd (369) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 5), .pdd (963) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 6), .pdd (708) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 7), .pdd (594) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((9, 5), .pdd (2620) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((9, 6), .pdd (1930) { m := 838, r := 0, t := 1 } 419 0 0 1)
      ]
    },
    {
      lamPrev := 3492300000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 39 / 2000, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500],
        ds := [1209 / 10000000, 6999 / 5000000, 27623 / 10000000, 36831 / 10000000, 12277 / 2500000, 32739 / 5000000, 10913 / 1250000, 58203 / 5000000, 158941 / 10000000],
        B' := 40389 / 100,
        cert := { m := 807, r := 39 / 50, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 802, r := 0, t := 1 }),
        ((2, 11), .pdd (27 / 2) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((2, 12), .pdd (66 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((2, 13), .dmax { m := 802, r := 0, t := 1 }),
        ((3, 9), .pdd (162 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 10), .pdd (153 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 7), .pdd (195 / 2) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 8), .pdd (398 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 9), .pdd (731 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 10), .pdd (691 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((7, 5), .pdd (1720) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 6), .pdd (1030) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 7), .pdd (750) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 8), .pdd (613) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 4), .pdd (7390) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 5), .pdd (2970) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 6), .pdd (1790) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 7), .pdd (1300) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((9, 4), .pdd (11700) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((9, 5), .pdd (4720) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((9, 6), .pdd (2840) { m := 838, r := 0, t := 1 } 419 0 0 1)
      ]
    },
    {
      lamPrev := 61223000000000000000000000,
      nextRow := {
        Rs := [9 / 800, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500],
        ds := [253 / 500000, 759 / 500000, 2463 / 1000000, 11 / 3125, 4871 / 1000000, 3273 / 500000, 8729 / 1000000, 11639 / 1000000, 7947 / 500000],
        B' := 39381 / 100,
        cert := { m := 787, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (291 / 100) { m := 807, r := 0, t := 1 } 404 0 0 1),
        ((1, 13), .dmax { m := 802, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 802, r := 0, t := 1 }),
        ((2, 10), .pdd (363 / 50) { m := 807, r := 0, t := 1 } 404 0 0 1),
        ((2, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 802, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_P_m3_i0_r5_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_mid3_fifteen_W_P (some B_mid2_fifteen_W_P) caps_15_w15_2 chain_15_P_m3_i0_r5 = true := by
  decide +kernel

def chain_15_P_m3_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 132172200 / 383,
  Dcell := 73429,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000],
    B' := 462,
    cert := { m := 924, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 108320000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 47 / 2000, 17 / 500, 91 / 2000, 113 / 2000, 147 / 2000, 41 / 500],
        ds := [347 / 5000000, 661 / 2000000, 2261 / 1250000, 24147 / 10000000, 17179 / 5000000, 45811 / 10000000, 30541 / 5000000, 81443 / 10000000],
        B' := 42637 / 100,
        cert := { m := 852, r := 37 / 50, t := 6 }
      },
      closures := [
        ((2, 13), .dmax { m := 802, r := 0, t := 1 }),
        ((3, 10), .pdd (89 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 11), .pdd (187 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 9), .pdd (389 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 10), .pdd (407 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((5, 7), .pdd (763 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 8), .pdd (789 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 9), .pdd (411 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 10), .dmax { m := 802, r := 0, t := 1 }),
        ((6, 7), .pdd (159) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 8), .pdd (165) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 9), .pdd (172) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 6), .pdd (260) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 7), .pdd (263) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 8), .pdd (271) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 5), .pdd (659) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 6), .pdd (563) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 7), .pdd (568) { m := 838, r := 0, t := 1 } 419 0 0 1)
      ]
    },
    {
      lamPrev := 936100000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 11 / 500, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000],
        ds := [1439 / 10000000, 8959 / 5000000, 25527 / 10000000, 4401 / 1250000, 9743 / 2000000, 65469 / 10000000, 21823 / 2500000, 11639 / 1000000],
        B' := 9804 / 25,
        cert := { m := 784, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 802, r := 0, t := 1 }),
        ((2, 10), .pdd (18) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((2, 11), .pdd (84 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((2, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 802, r := 0, t := 1 }),
        ((3, 9), .pdd (47) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 10), .pdd (214 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 7), .pdd (146) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 8), .pdd (121) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 9), .pdd (106) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 10), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((5, 7), .pdd (308) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 8), .pdd (255) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 9), .pdd (223) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 10), .dmax { m := 802, r := 0, t := 1 }),
        ((6, 6), .pdd (811) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 7), .pdd (608) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 8), .pdd (503) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 9), .pdd (441) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 5), .pdd (2660) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 6), .pdd (1500) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 7), .pdd (1120) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 8), .pdd (930) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 4), .pdd (12800) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 5), .pdd (4610) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 6), .pdd (2600) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((8, 7), .pdd (1950) { m := 838, r := 0, t := 1 } 419 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_m3_i0_r6_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_mid3_fifteen_W_P (some B_mid2_fifteen_W_P) caps_15_w15_2 chain_15_P_m3_i0_r6 = true := by
  decide +kernel

def chain_15_P_m3_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 885067500 / 121,
  Dcell := 1180090,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000],
    B' := 1787 / 4,
    cert := { m := 893, r := 1 / 2, t := 4 }
  },
  steps := [
    {
      lamPrev := 10745000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 3 / 100, 11 / 250, 227 / 4000, 279 / 4000, 167 / 2000],
        ds := [347 / 5000000, 3857 / 5000000, 27587 / 10000000, 3747 / 1000000, 1249 / 250000, 33307 / 5000000, 88819 / 10000000],
        B' := 7839 / 20,
        cert := { m := 783, r := 9 / 10, t := 8 }
      },
      closures := [
        ((2, 12), .pdd (25 / 2) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((2, 13), .dmax { m := 802, r := 0, t := 1 }),
        ((3, 9), .pdd (1277 / 50) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 10), .pdd (25) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 11), .pdd (124 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 8), .pdd (547 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 9), .pdd (105 / 2) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 10), .pdd (257 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((5, 7), .pdd (121) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 8), .pdd (113) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 9), .pdd (108) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 10), .dmax { m := 802, r := 0, t := 1 }),
        ((6, 6), .pdd (273) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 7), .pdd (239) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 8), .pdd (222) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 9), .pdd (213) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 5), .pdd (660) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 6), .pdd (513) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 7), .pdd (449) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((7, 8), .pdd (417) { m := 838, r := 0, t := 1 } 419 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_m3_i0_r7_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_mid3_fifteen_W_P (some B_mid2_fifteen_W_P) caps_15_w15_2 chain_15_P_m3_i0_r7 = true := by
  decide +kernel

def chain_15_P_m3_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 244469385000 / 1093,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000],
    B' := 21533 / 50,
    cert := { m := 861, r := 8 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 946410000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 43 / 2000, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000],
        ds := [1439 / 10000000, 2131 / 1250000, 26397 / 10000000, 4401 / 1250000, 9743 / 2000000, 65773 / 10000000],
        B' := 9296 / 25,
        cert := { m := 743, r := 17 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 802, r := 0, t := 1 }),
        ((2, 10), .pdd (89 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((2, 11), .pdd (167 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((2, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 802, r := 0, t := 1 }),
        ((3, 9), .pdd (228 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 10), .pdd (208 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 7), .pdd (141) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 8), .pdd (117) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 9), .pdd (103) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 10), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((5, 7), .pdd (296) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 8), .pdd (246) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 9), .pdd (217) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 10), .dmax { m := 802, r := 0, t := 1 }),
        ((6, 6), .pdd (775) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 7), .pdd (585) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 8), .pdd (486) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((6, 9), .pdd (428) { m := 838, r := 0, t := 1 } 419 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_m3_i0_r8_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_mid3_fifteen_W_P (some B_mid2_fifteen_W_P) caps_15_w15_2 chain_15_P_m3_i0_r8 = true := by
  decide +kernel

def chain_15_P_m3_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 14416259765625 / 34,
  Dcell := 38443359375,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000],
    B' := 44201 / 100,
    cert := { m := 884, r := 1 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 3209800000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 19 / 1000, 67 / 2000, 179 / 4000, 227 / 4000],
        ds := [999 / 10000000, 6719 / 5000000, 27819 / 10000000, 9273 / 2500000, 49457 / 10000000],
        B' := 39439 / 100,
        cert := { m := 788, r := 39 / 50, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 802, r := 0, t := 1 }),
        ((2, 11), .pdd (27 / 2) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((2, 12), .pdd (66 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((2, 13), .dmax { m := 802, r := 0, t := 1 }),
        ((3, 9), .pdd (63 / 2) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 10), .pdd (299 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 11), .pdd (144 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((3, 12), .dmax { m := 802, r := 0, t := 1 }),
        ((4, 7), .pdd (437 / 5) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 8), .pdd (771 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 9), .pdd (71) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 10), .pdd (673 / 10) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((4, 11), .dmax { m := 802, r := 0, t := 1 }),
        ((5, 7), .pdd (184) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 8), .pdd (162) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 9), .pdd (150) { m := 838, r := 0, t := 1 } 419 0 0 1),
        ((5, 10), .dmax { m := 802, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_P_m3_i0_r9_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_mid3_fifteen_W_P (some B_mid2_fifteen_W_P) caps_15_w15_2 chain_15_P_m3_i0_r9 = true := by
  decide +kernel

private def Wlo_15_P_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_15_P_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 15 / 2

private def capsOf_15_P_m3 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_15_w15_2

private def chainOf_15_P_m3 (iv : Fin 1) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_15_P_m3_i0_r4
  | _, 1 => chain_15_P_m3_i0_r5
  | _, 2 => chain_15_P_m3_i0_r6
  | _, 3 => chain_15_P_m3_i0_r7
  | _, 4 => chain_15_P_m3_i0_r8
  | _, _ => chain_15_P_m3_i0_r9

private def ivList_15_P_m3 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_fifteen_W_P_m3
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 15 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fifteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 15 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid3_fifteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 720720 B_tgt_fifteen_W_P primes_fifteen_W_P
    397 16 47 1000 modulus_fifteen_W_P primes_fifteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_fifteen_W_P.toFinset, q) = NQ_fifteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 720720) (hpc.2.2.1.trans mod_fifteen_W_P_eq.symm)
  have hdvd : 720720 * NQ_fifteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_15_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 15) (M := 128)
    (by omega) hprev v hv hprim
    (D := 720720) (N_Q := NQ_fifteen_W_P) (Q := primes_fifteen_W_P.toFinset) (facs := facsBase15)
    (tab := GcdShiftGen.dmaxTable 15) (Mn := StagedCells.sharpM_15)
    (B_mid := B_mid3_fifteen_W_P) (B_prior := (some B_mid2_fifteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_15_ok hdvd GcdShiftGen.checkDmaxTable_15_ok sharpM_15_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_fifteen_W_P_m2 hprev hprime_divs v hv hprim)
    ivList_15_P_m3 Wlo_15_P_m3 Whi_15_P_m3 capsOf_15_P_m3 (fun _ => Fin 6) chainOf_15_P_m3
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_15_P_m3], by norm_num [Wlo_15_P_m3]; linarith, by norm_num [Whi_15_P_m3]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 15 := by
      have h := rieszDelta_fifteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 15) (r_hi := 9) (by omega) hδ
      scCap15 38443359375 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap15 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap15 r a ≤ (chainOf_15_P_m3 iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap15 4 a ≤ 365 := scCap15_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap15 5 a ≤ 5475 := scCap15_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap15 6 a ≤ 73429 := scCap15_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap15 7 a ≤ 1180090 := scCap15_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap15 8 a ≤ 27163265 := scCap15_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap15 9 a ≤ 38443359375 := scCap15_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_15_P_m3 iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 15) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_15_P_m3 iv ⟨5, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_15_P_m3 iv ⟨5, by omega⟩).Dcell = 38443359375 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_15_P_m3 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_15_P_m3_i0_r4 from rfl]; dsimp only [chain_15_P_m3_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (1634 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P_m3 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_15_P_m3_i0_r5 from rfl]; dsimp only [chain_15_P_m3_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (2509 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P_m3 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_15_P_m3_i0_r6 from rfl]; dsimp only [chain_15_P_m3_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (383 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P_m3 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_15_P_m3_i0_r7 from rfl]; dsimp only [chain_15_P_m3_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (726 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P_m3 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_15_P_m3_i0_r8 from rfl]; dsimp only [chain_15_P_m3_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (1093 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P_m3 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_15_P_m3_i0_r9 from rfl]; dsimp only [chain_15_P_m3_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (408 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_15_w15_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_15_P_m3, caps_15_w15_2] using hRle) (by simpa [capsOf_15_P_m3, caps_15_w15_2] using hcap_ne) s hs
      simpa [Whi_15_P_m3] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_15_P_m3_i0_r4_ok
      · exact chain_15_P_m3_i0_r5_ok
      · exact chain_15_P_m3_i0_r6_ok
      · exact chain_15_P_m3_i0_r7_ok
      · exact chain_15_P_m3_i0_r8_ok
      · exact chain_15_P_m3_i0_r9_ok

def caps_15_w9_4_pairs : List (ℕ × ℕ) :=
  [(9, 800), (9, 400), (67, 2000), (9, 200), (233, 4000), (291, 4000), (89, 1000), (427, 4000), (127, 1000), (301, 2000), (357, 2000), (171, 800), (1047, 4000), (0, 1)]
def caps_15_w9_4 : List ℚ := ratCapsToList caps_15_w9_4_pairs
theorem caps_15_w9_4_ok : checkRatCapsNat 15 128 9 4 caps_15_w9_4_pairs = true := by
  decide +kernel

def chain_15_P_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 821250 / 817,
  Dcell := 365,
  W_lo := 1 / 2,
  W_hi := 9 / 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000],
    B' := 48291 / 100,
    cert := { m := 965, r := 41 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 3003200000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 112, 2 / 125, 53 / 2000, 83 / 2000, 109 / 2000, 61 / 1000, 147 / 2000, 171 / 2000, 5 / 48],
        ds := [347 / 5000000, 1247 / 5000000, 141 / 200000, 2231 / 1250000, 27409 / 10000000, 18273 / 5000000, 48729 / 10000000, 64973 / 10000000, 86631 / 10000000, 141603 / 10000000],
        B' := 9367 / 20,
        cert := { m := 936, r := 7 / 10, t := 4 }
      },
      closures := [
        ((3, 11), .pdd (113 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .pdd (59 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (359 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .pdd (489 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (78 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (113 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (157 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (187 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (299 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (867 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (489 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (903 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (72 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (909 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (84 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (367 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (169 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 430790000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 9 / 1000, 1 / 50, 17 / 500, 11 / 250, 113 / 2000, 147 / 2000, 17 / 200, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 509 / 2000000, 6379 / 5000000, 10731 / 5000000, 3577 / 1250000, 7631 / 2000000, 25437 / 5000000, 67833 / 10000000, 22611 / 2500000, 120593 / 10000000],
        B' := 92391 / 200,
        cert := { m := 923, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (199 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (57 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 9), .pdd (321 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (421 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .pdd (549 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (533 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (36 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (236 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (719 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (21 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (71 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (181 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (59 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (173 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (727 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (141 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (116 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (137 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (133 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 183660000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 9 / 400, 17 / 500, 13 / 250, 8 / 125, 147 / 2000, 97 / 1000, 97 / 1000, 231 / 2000],
        ds := [347 / 5000000, 661 / 2000000, 2031 / 1250000, 25697 / 10000000, 34263 / 10000000, 9137 / 2000000, 30457 / 5000000, 81219 / 10000000, 27073 / 2500000, 78617 / 5000000],
        B' := 89617 / 200,
        cert := { m := 896, r := 17 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (11 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (121 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (77 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (15 / 4) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (263 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (689 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (881 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 6), .pdd (491 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (761 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (107 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (14) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (393 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (71 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (22) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 4), .pdd (14) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 5), .pdd (323 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 28905000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 53 / 2000, 11 / 250, 113 / 2000, 291 / 4000, 89 / 1000, 97 / 1000, 1 / 8, 53 / 400],
        ds := [347 / 5000000, 3857 / 5000000, 9839 / 5000000, 34613 / 10000000, 46151 / 10000000, 12307 / 2000000, 82047 / 10000000, 27349 / 2500000, 72931 / 5000000, 194483 / 10000000],
        B' := 85059 / 200,
        cert := { m := 850, r := 59 / 100, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (211 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 10), .pdd (331 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (101 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 8), .pdd (201 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (123 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (597 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (649 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (167 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (51 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (62 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 6), .pdd (421 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (58 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (15) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (183 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 5), .pdd (961 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (74 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (102 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (263 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 4), .pdd (14) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (127 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (391 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 4), .pdd (291 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 5), .pdd (527 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 1384400000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 11 / 500, 67 / 2000, 9 / 200, 233 / 4000, 291 / 4000, 89 / 1000, 427 / 4000, 127 / 1000, 301 / 2000],
        ds := [1439 / 10000000, 8959 / 5000000, 25527 / 10000000, 18053 / 5000000, 54717 / 10000000, 18993 / 2500000, 26153 / 2500000, 139483 / 10000000, 94659 / 5000000, 260823 / 10000000],
        B' := 16023 / 40,
        cert := { m := 801, r := 3 / 20, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (121 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 11), .pdd (11 / 4) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .pdd (307 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (517 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (287 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 7), .pdd (237 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 8), .pdd (53 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (58 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (64 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 6), .pdd (84 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 7), .pdd (96 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (43 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (47 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((8, 4), .pdd (322 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (391 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (921 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (105) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 4), .pdd (981 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (119) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (140) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 3), .pdd (185 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 4), .pdd (137) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 5), .pdd (166) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 51280000000000000000000000,
      nextRow := {
        Rs := [9 / 800, 9 / 400, 67 / 2000, 9 / 200, 233 / 4000, 291 / 4000, 89 / 1000, 427 / 4000, 127 / 1000, 301 / 2000],
        ds := [253 / 500000, 759 / 500000, 2463 / 1000000, 361 / 100000, 5471 / 1000000, 7597 / 1000000, 10461 / 1000000, 3487 / 250000, 18931 / 1000000, 13041 / 500000],
        B' := 19633 / 50,
        cert := { m := 785, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (57 / 25) { m := 801, r := 0, t := 1 } 401 0 0 1),
        ((1, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (27 / 5) { m := 801, r := 0, t := 1 } 401 0 0 1),
        ((2, 11), .dmax { m := 792, r := 2 / 5, t := 2 }),
        ((2, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_P_i0_r4_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w9_4 chain_15_P_i0_r4 = true := by
  decide +kernel

def chain_15_P_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 49275000 / 2509,
  Dcell := 5475,
  W_lo := 1 / 2,
  W_hi := 9 / 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000],
    B' := 94979 / 200,
    cert := { m := 949, r := 79 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 791570000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 112, 1 / 50, 13 / 400, 11 / 250, 113 / 2000, 71 / 1000, 147 / 2000, 97 / 1000],
        ds := [347 / 5000000, 1247 / 5000000, 12809 / 10000000, 20749 / 10000000, 13833 / 5000000, 4611 / 1250000, 1537 / 312500, 65579 / 10000000, 160253 / 10000000],
        B' := 44821 / 100,
        cert := { m := 896, r := 21 / 50, t := 4 }
      },
      closures := [
        ((3, 11), .pdd (61 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .pdd (309 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (271 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (189 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .pdd (5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (189 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (569 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (159 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (239 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (186 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (56 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (49 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (857 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (67 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (66 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (231 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (773 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (33 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 22563000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 27 / 1000, 11 / 250, 113 / 2000, 291 / 4000, 89 / 1000, 97 / 1000, 119 / 1000],
        ds := [347 / 5000000, 3857 / 5000000, 20747 / 10000000, 9001 / 2500000, 24003 / 5000000, 64009 / 10000000, 42673 / 5000000, 22759 / 2000000, 9503 / 500000],
        B' := 20709 / 50,
        cert := { m := 828, r := 9 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (221 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (68 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (171 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (83 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 8), .pdd (189 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (629 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (119 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (196 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (52 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (131 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 6), .pdd (761 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (107 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (141 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (93 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 5), .pdd (851 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (133 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (187 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (247 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (92 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (144 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (202 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 4), .pdd (141 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (263 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (206 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 241390000000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 9 / 400, 67 / 2000, 9 / 200, 233 / 4000, 291 / 4000, 89 / 1000, 427 / 4000, 127 / 1000],
        ds := [3239 / 10000000, 1063 / 625000, 24637 / 10000000, 18053 / 5000000, 54717 / 10000000, 18993 / 2500000, 26153 / 2500000, 139483 / 10000000, 94659 / 5000000],
        B' := 78019 / 200,
        cert := { m := 780, r := 19 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (97 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (93 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 11), .pdd (81 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (813 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (897 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 7), .pdd (76 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 8), .pdd (81 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (91 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 6), .pdd (293 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 7), .pdd (309 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (33) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (369 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((8, 4), .pdd (148) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (152) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (160) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (169) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 4), .pdd (225) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (232) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (244) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_i0_r5_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w9_4 chain_15_P_i0_r5 = true := by
  decide +kernel

def chain_15_P_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 132172200 / 383,
  Dcell := 73429,
  W_lo := 1 / 2,
  W_hi := 9 / 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000],
    B' := 462,
    cert := { m := 924, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 108320000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 1 / 40, 69 / 2000, 1 / 20, 117 / 2000, 147 / 2000, 23 / 250],
        ds := [347 / 5000000, 661 / 2000000, 18687 / 10000000, 24917 / 10000000, 38259 / 10000000, 12753 / 2500000, 9899 / 1250000, 122457 / 10000000],
        B' := 41927 / 100,
        cert := { m := 838, r := 27 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 10), .pdd (243 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (153 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 8), .pdd (313 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (439 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (579 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (187 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (143 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (401 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (53 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 6), .pdd (99 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (857 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (131 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (92 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (439 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (76 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (116 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (727 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (137 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (119 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 363280000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 9 / 400, 67 / 2000, 9 / 200, 233 / 4000, 291 / 4000, 89 / 1000, 427 / 4000],
        ds := [1959 / 10000000, 1143 / 625000, 24637 / 10000000, 18053 / 5000000, 54717 / 10000000, 18993 / 2500000, 26153 / 2500000, 139483 / 10000000],
        B' := 77013 / 200,
        cert := { m := 770, r := 13 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (967 / 500) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (33 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 11), .pdd (91 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (178 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (199 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 7), .pdd (12) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 8), .pdd (14) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (159 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 6), .pdd (20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 7), .pdd (243 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (142 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (323 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((6, 6), .pdd (379 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (459 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (537 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (306 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 5), .pdd (289 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (332 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (161 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (471 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 4), .pdd (413 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (477 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (110) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (133) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_i0_r6_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w9_4 chain_15_P_i0_r6 = true := by
  decide +kernel

def chain_15_P_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 885067500 / 121,
  Dcell := 1180090,
  W_lo := 1 / 2,
  W_hi := 9 / 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000],
    B' := 1787 / 4,
    cert := { m := 893, r := 1 / 2, t := 4 }
  },
  steps := [
    {
      lamPrev := 10745000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 13 / 400, 11 / 250, 113 / 2000, 291 / 4000, 89 / 1000],
        ds := [347 / 5000000, 3857 / 5000000, 2901 / 1000000, 38681 / 10000000, 2063 / 400000, 16211 / 2000000, 54037 / 5000000],
        B' := 77631 / 200,
        cert := { m := 776, r := 31 / 100, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (51 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (27 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (167 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (399 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 8), .pdd (117 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (151 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (373 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (707 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (971 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (25 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((6, 6), .pdd (843 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (127 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (87 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (45 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 5), .pdd (859 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (74 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (111 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (61 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_i0_r7_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w9_4 chain_15_P_i0_r7 = true := by
  decide +kernel

def chain_15_P_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 244469385000 / 1093,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 9 / 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000],
    B' := 86131 / 200,
    cert := { m := 861, r := 31 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 946410000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 9 / 400, 67 / 2000, 9 / 200, 233 / 4000, 291 / 4000],
        ds := [1439 / 10000000, 18619 / 10000000, 12413 / 5000000, 18053 / 5000000, 54717 / 10000000, 18993 / 2500000],
        B' := 739 / 2,
        cert := { m := 739, r := 0, t := 1 }
      },
      closures := [
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (251 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 11), .pdd (283 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .pdd (63 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (131 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (151 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 7), .pdd (807 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 8), .pdd (991 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (117 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (27 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 6), .pdd (63 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 7), .pdd (82 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (201 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (119 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((6, 6), .pdd (239 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (31) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (38) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (45) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_i0_r8_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w9_4 chain_15_P_i0_r8 = true := by
  decide +kernel

def chain_15_P_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 14416259765625 / 34,
  Dcell := 38443359375,
  W_lo := 1 / 2,
  W_hi := 9 / 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000],
    B' := 44201 / 100,
    cert := { m := 884, r := 1 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 3209800000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 50, 67 / 2000, 9 / 200, 233 / 4000],
        ds := [347 / 5000000, 1913 / 1250000, 13927 / 5000000, 37139 / 10000000, 54717 / 10000000],
        B' := 39537 / 100,
        cert := { m := 790, r := 37 / 50, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (227 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .pdd (13 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (181 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (433 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (101 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 7), .pdd (251 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 8), .pdd (327 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (811 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (969 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 6), .pdd (363 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 7), .pdd (51 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (133 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (33 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .dmax { m := 792, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_P_i0_r9_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w9_4 chain_15_P_i0_r9 = true := by
  decide +kernel

def caps_15_w4_1_pairs : List (ℕ × ℕ) :=
  [(9, 800), (9, 400), (67, 2000), (179, 4000), (227, 4000), (279, 4000), (339, 4000), (407, 4000), (121, 1000), (287, 2000), (683, 4000), (41, 200), (63, 250), (0, 1)]
def caps_15_w4_1 : List ℚ := ratCapsToList caps_15_w4_1_pairs
theorem caps_15_w4_1_ok : checkRatCapsNat 15 128 4 1 caps_15_w4_1_pairs = true := by
  decide +kernel

def chain_15_P_i1_r4 : WIntervalChainRat := {
  r := 4,
  X := 456250 / 663,
  Dcell := 365,
  W_lo := 9 / 4,
  W_hi := 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000],
    B' := 48007 / 100,
    cert := { m := 960, r := 7 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 3003200000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 112, 2 / 125, 53 / 2000, 83 / 2000, 109 / 2000, 61 / 1000, 147 / 2000, 171 / 2000, 5 / 48],
        ds := [347 / 5000000, 1247 / 5000000, 141 / 200000, 2231 / 1250000, 27409 / 10000000, 18273 / 5000000, 48729 / 10000000, 64973 / 10000000, 86631 / 10000000, 141603 / 10000000],
        B' := 93101 / 200,
        cert := { m := 931, r := 1 / 100, t := 2 }
      },
      closures := [
        ((3, 11), .pdd (113 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .pdd (59 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (359 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .pdd (489 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (78 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (113 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (157 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (187 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (299 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (867 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (489 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (903 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (72 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (909 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (84 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (367 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (169 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 430790000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 9 / 1000, 1 / 50, 17 / 500, 11 / 250, 113 / 2000, 147 / 2000, 17 / 200, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 509 / 2000000, 6379 / 5000000, 10731 / 5000000, 3577 / 1250000, 7631 / 2000000, 25437 / 5000000, 67833 / 10000000, 22611 / 2500000, 120593 / 10000000],
        B' := 45911 / 100,
        cert := { m := 918, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (199 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (57 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 9), .pdd (321 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (421 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .pdd (549 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (533 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (36 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (236 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (719 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (21 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (71 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (181 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (59 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (173 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (727 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (141 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (116 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (137 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (133 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 183660000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 9 / 400, 17 / 500, 13 / 250, 8 / 125, 147 / 2000, 97 / 1000, 97 / 1000, 231 / 2000],
        ds := [347 / 5000000, 661 / 2000000, 2031 / 1250000, 25697 / 10000000, 34263 / 10000000, 9137 / 2000000, 30457 / 5000000, 81219 / 10000000, 27073 / 2500000, 78617 / 5000000],
        B' := 89049 / 200,
        cert := { m := 890, r := 49 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (11 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (121 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (77 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (15 / 4) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (263 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (689 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (881 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 6), .pdd (491 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (761 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (107 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (14) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (393 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (71 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (22) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 4), .pdd (14) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 5), .pdd (323 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 28905000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 53 / 2000, 11 / 250, 227 / 4000, 279 / 4000, 339 / 4000, 97 / 1000, 121 / 1000, 53 / 400],
        ds := [347 / 5000000, 3857 / 5000000, 9839 / 5000000, 34613 / 10000000, 46151 / 10000000, 12307 / 2000000, 82047 / 10000000, 27349 / 2500000, 72931 / 5000000, 194483 / 10000000],
        B' := 84491 / 200,
        cert := { m := 844, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (211 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 10), .pdd (331 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (101 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 8), .pdd (201 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (123 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (597 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (161 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (207 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (101 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (123 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 6), .pdd (46 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (127 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (82 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 5), .pdd (54 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (167 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (23) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (148 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 4), .pdd (78 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (141 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (433 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 4), .pdd (291 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 5), .pdd (527 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 1384400000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 11 / 500, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 339 / 4000, 407 / 4000, 121 / 1000, 287 / 2000],
        ds := [1439 / 10000000, 8959 / 5000000, 25527 / 10000000, 4401 / 1250000, 9743 / 2000000, 65773 / 10000000, 9269 / 1000000, 126807 / 10000000, 343 / 20000, 119013 / 5000000],
        B' := 16117 / 40,
        cert := { m := 805, r := 17 / 20, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (121 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 11), .pdd (11 / 4) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .pdd (307 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (517 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (287 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 7), .pdd (191 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 8), .pdd (107 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (117 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (129 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((8, 4), .pdd (368 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (447 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (105) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (120) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 3), .pdd (109) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 4), .pdd (162) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 5), .pdd (196) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 102460000000000000000000000,
      nextRow := {
        Rs := [21 / 2000, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 339 / 4000, 407 / 4000, 121 / 1000, 287 / 2000],
        ds := [4409 / 10000000, 7919 / 5000000, 24637 / 10000000, 4401 / 1250000, 9743 / 2000000, 65773 / 10000000, 9269 / 1000000, 126807 / 10000000, 343 / 20000, 119013 / 5000000],
        B' := 9893 / 25,
        cert := { m := 791, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (52 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((1, 13), .pdd (221 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (471 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 11), .pdd (503 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_P_i1_r4_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w4_1 chain_15_P_i1_r4 = true := by
  decide +kernel

def chain_15_P_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 492750000 / 29587,
  Dcell := 5475,
  W_lo := 9 / 4,
  W_hi := 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000],
    B' := 94731 / 200,
    cert := { m := 947, r := 31 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 791570000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 112, 1 / 50, 13 / 400, 11 / 250, 113 / 2000, 71 / 1000, 147 / 2000, 97 / 1000],
        ds := [347 / 5000000, 1247 / 5000000, 12809 / 10000000, 20749 / 10000000, 13833 / 5000000, 4611 / 1250000, 1537 / 312500, 65579 / 10000000, 160253 / 10000000],
        B' := 17879 / 40,
        cert := { m := 893, r := 19 / 20, t := 6 }
      },
      closures := [
        ((3, 11), .pdd (61 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .pdd (309 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (271 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (189 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .pdd (5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (189 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (569 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (159 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (239 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (186 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (56 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (49 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (857 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (67 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (66 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (231 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (773 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (33 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 22563000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 27 / 1000, 11 / 250, 227 / 4000, 279 / 4000, 339 / 4000, 97 / 1000, 119 / 1000],
        ds := [347 / 5000000, 3857 / 5000000, 20747 / 10000000, 9001 / 2500000, 24003 / 5000000, 64009 / 10000000, 42673 / 5000000, 22759 / 2000000, 9503 / 500000],
        B' := 20647 / 50,
        cert := { m := 825, r := 22 / 25, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (221 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (68 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (171 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (83 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 8), .pdd (189 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (629 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (59 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (389 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (103 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (13) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 6), .pdd (831 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (117 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (77 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (203 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 5), .pdd (959 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (15) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (211 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (139 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (92 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (144 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (202 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 4), .pdd (141 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (263 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (206 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 241390000000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 339 / 4000, 407 / 4000, 121 / 1000],
        ds := [3239 / 10000000, 1063 / 625000, 24637 / 10000000, 4401 / 1250000, 9743 / 2000000, 65773 / 10000000, 9269 / 1000000, 126807 / 10000000, 343 / 20000],
        B' := 9834 / 25,
        cert := { m := 786, r := 18 / 25, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (97 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (93 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 11), .pdd (81 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (813 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (897 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 7), .pdd (77 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 8), .pdd (82 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (183 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((8, 4), .pdd (169) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (174) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (183) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (194) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 4), .pdd (263) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (270) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (285) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_i1_r5_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w4_1 chain_15_P_i1_r5 = true := by
  decide +kernel

def chain_15_P_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 132172200 / 383,
  Dcell := 73429,
  W_lo := 9 / 4,
  W_hi := 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000],
    B' := 462,
    cert := { m := 924, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 108320000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 1 / 40, 69 / 2000, 1 / 20, 117 / 2000, 147 / 2000, 23 / 250],
        ds := [347 / 5000000, 661 / 2000000, 18687 / 10000000, 24917 / 10000000, 38259 / 10000000, 12753 / 2500000, 9899 / 1250000, 122457 / 10000000],
        B' := 41927 / 100,
        cert := { m := 838, r := 27 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 10), .pdd (243 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (153 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 8), .pdd (313 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (439 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (579 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (187 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (143 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (401 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (53 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 6), .pdd (99 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (857 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (131 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (92 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (439 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (76 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (116 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (727 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (137 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (119 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 363280000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 339 / 4000, 407 / 4000],
        ds := [1959 / 10000000, 1143 / 625000, 24637 / 10000000, 4401 / 1250000, 9743 / 2000000, 65773 / 10000000, 9269 / 1000000, 126807 / 10000000],
        B' := 38883 / 100,
        cert := { m := 777, r := 33 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (967 / 500) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (33 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 11), .pdd (91 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (178 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (199 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 7), .pdd (121 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 8), .pdd (141 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (161 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (127 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (297 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (169 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((6, 6), .pdd (207 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (251 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (587 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (334 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 5), .pdd (326 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (749 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (454 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (106) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 4), .pdd (472 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (109) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (125) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (152) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_i1_r6_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w4_1 chain_15_P_i1_r6 = true := by
  decide +kernel

def chain_15_P_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 885067500 / 121,
  Dcell := 1180090,
  W_lo := 9 / 4,
  W_hi := 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000],
    B' := 1787 / 4,
    cert := { m := 893, r := 1 / 2, t := 4 }
  },
  steps := [
    {
      lamPrev := 10745000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 13 / 400, 11 / 250, 227 / 4000, 279 / 4000, 339 / 4000],
        ds := [347 / 5000000, 3857 / 5000000, 28723 / 10000000, 19149 / 5000000, 6383 / 1250000, 34043 / 5000000, 9269 / 1000000],
        B' := 9771 / 25,
        cert := { m := 781, r := 17 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (51 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (27 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (167 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (399 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 8), .pdd (117 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (151 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (373 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (701 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (963 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (62 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((6, 6), .pdd (921 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (69 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (19) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (123 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 5), .pdd (242 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (167 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (251 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (172 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_i1_r7_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w4_1 chain_15_P_i1_r7 = true := by
  decide +kernel

def chain_15_P_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 244469385000 / 1093,
  Dcell := 27163265,
  W_lo := 9 / 4,
  W_hi := 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000],
    B' := 86131 / 200,
    cert := { m := 861, r := 31 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 946410000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000],
        ds := [1439 / 10000000, 18619 / 10000000, 12413 / 5000000, 4401 / 1250000, 9743 / 2000000, 65773 / 10000000],
        B' := 9291 / 25,
        cert := { m := 743, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (251 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 11), .pdd (283 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .pdd (63 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (131 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (151 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 7), .pdd (813 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 8), .pdd (999 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (59 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (68 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (171 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (211 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (249 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((6, 6), .pdd (261 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (169 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (208 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (246 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_i1_r8_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w4_1 chain_15_P_i1_r8 = true := by
  decide +kernel

def chain_15_P_i1_r9 : WIntervalChainRat := {
  r := 9,
  X := 14416259765625 / 34,
  Dcell := 38443359375,
  W_lo := 9 / 4,
  W_hi := 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000],
    B' := 44201 / 100,
    cert := { m := 884, r := 1 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 3209800000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 50, 67 / 2000, 179 / 4000, 227 / 4000],
        ds := [347 / 5000000, 1913 / 1250000, 343 / 125000, 36587 / 10000000, 48783 / 10000000],
        B' := 79291 / 200,
        cert := { m := 792, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (227 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .pdd (13 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (181 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (433 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (101 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 7), .pdd (253 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 8), .pdd (659 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (817 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (977 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (107 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (139 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (86 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .dmax { m := 792, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 7390600000000000000000000,
      nextRow := {
        Rs := [9 / 800, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000],
        ds := [253 / 500000, 759 / 500000, 2463 / 1000000, 11 / 3125, 4871 / 1000000],
        B' := 38273 / 100,
        cert := { m := 765, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (229 / 100) { m := 792, r := 0, t := 1 } 397 0 0 1),
        ((1, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (271 / 50) { m := 792, r := 0, t := 1 } 397 0 0 1),
        ((2, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_P_i1_r9_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w4_1 chain_15_P_i1_r9 = true := by
  decide +kernel

def chain_15_P_i2_r4 : WIntervalChainRat := {
  r := 4,
  X := 6570000 / 35189,
  Dcell := 365,
  W_lo := 4,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000],
    B' := 94057 / 200,
    cert := { m := 940, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 3003200000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 112, 2 / 125, 53 / 2000, 83 / 2000, 109 / 2000, 61 / 1000, 147 / 2000, 171 / 2000, 5 / 48],
        ds := [347 / 5000000, 1247 / 5000000, 141 / 200000, 2231 / 1250000, 27409 / 10000000, 18273 / 5000000, 48729 / 10000000, 64973 / 10000000, 86631 / 10000000, 141603 / 10000000],
        B' := 11393 / 25,
        cert := { m := 911, r := 11 / 25, t := 6 }
      },
      closures := [
        ((3, 11), .pdd (113 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .pdd (59 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (359 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .pdd (489 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (78 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (113 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (157 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (187 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (299 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (867 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (489 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (903 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (72 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (909 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (84 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (367 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (169 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 430790000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 9 / 1000, 1 / 50, 17 / 500, 11 / 250, 113 / 2000, 147 / 2000, 17 / 200, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 509 / 2000000, 6379 / 5000000, 10731 / 5000000, 3577 / 1250000, 7631 / 2000000, 25437 / 5000000, 67833 / 10000000, 22611 / 2500000, 120593 / 10000000],
        B' := 44933 / 100,
        cert := { m := 898, r := 33 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (199 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (57 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 9), .pdd (321 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (421 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .pdd (549 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (533 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (36 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (236 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (719 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (21 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (71 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (181 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (59 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (173 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (727 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (141 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (116 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (137 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (133 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 183660000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 9 / 400, 17 / 500, 13 / 250, 8 / 125, 147 / 2000, 97 / 1000, 97 / 1000, 231 / 2000],
        ds := [347 / 5000000, 661 / 2000000, 2031 / 1250000, 25697 / 10000000, 34263 / 10000000, 9137 / 2000000, 30457 / 5000000, 81219 / 10000000, 27073 / 2500000, 78617 / 5000000],
        B' := 21773 / 50,
        cert := { m := 870, r := 23 / 25, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (11 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (121 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (77 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (15 / 4) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (263 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (689 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (881 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 6), .pdd (491 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (761 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (107 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (14) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (393 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (71 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (22) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 4), .pdd (14) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 5), .pdd (323 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 28905000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 53 / 2000, 11 / 250, 227 / 4000, 279 / 4000, 21 / 250, 97 / 1000, 59 / 500, 53 / 400],
        ds := [347 / 5000000, 3857 / 5000000, 9839 / 5000000, 34613 / 10000000, 46151 / 10000000, 12307 / 2000000, 82047 / 10000000, 27349 / 2500000, 72931 / 5000000, 194483 / 10000000],
        B' := 41267 / 100,
        cert := { m := 825, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (211 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 10), .pdd (331 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (101 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 8), .pdd (201 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (123 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (597 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (161 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (207 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (101 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (123 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 6), .pdd (46 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (127 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (82 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 5), .pdd (111 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (17) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (47 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (303 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 4), .pdd (84 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (61 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (234 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 4), .pdd (291 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 5), .pdd (527 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 1384400000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 11 / 500, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500, 279 / 2000],
        ds := [1439 / 10000000, 8959 / 5000000, 25527 / 10000000, 4401 / 1250000, 9743 / 2000000, 65469 / 10000000, 21823 / 2500000, 11639 / 1000000, 158941 / 10000000, 221427 / 10000000],
        B' := 79077 / 200,
        cert := { m := 790, r := 77 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (121 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 11), .pdd (11 / 4) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .pdd (307 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (517 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (287 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 7), .pdd (191 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 8), .pdd (107 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (117 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (129 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((8, 4), .pdd (389 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (189 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (111) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (127) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 3), .pdd (121) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 4), .pdd (179) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((10, 5), .pdd (217) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_i2_r4_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w15_2 chain_15_P_i2_r4 = true := by
  decide +kernel

def chain_15_P_i2_r5 : WIntervalChainRat := {
  r := 5,
  X := 492750000 / 88007,
  Dcell := 5475,
  W_lo := 4,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000],
    B' := 11637 / 25,
    cert := { m := 930, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 791570000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 112, 1 / 50, 13 / 400, 11 / 250, 113 / 2000, 71 / 1000, 147 / 2000, 97 / 1000],
        ds := [347 / 5000000, 1247 / 5000000, 12809 / 10000000, 20749 / 10000000, 13833 / 5000000, 4611 / 1250000, 1537 / 312500, 65579 / 10000000, 160253 / 10000000],
        B' := 2194 / 5,
        cert := { m := 877, r := 3 / 5, t := 4 }
      },
      closures := [
        ((3, 11), .pdd (61 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .pdd (309 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (271 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (189 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .pdd (5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (189 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (569 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (159 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (239 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (186 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (56 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (49 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (857 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (67 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (66 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (231 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (773 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (33 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 22563000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 27 / 1000, 11 / 250, 227 / 4000, 279 / 4000, 21 / 250, 97 / 1000, 59 / 500],
        ds := [347 / 5000000, 3857 / 5000000, 20747 / 10000000, 9001 / 2500000, 24003 / 5000000, 64009 / 10000000, 42673 / 5000000, 22759 / 2000000, 180581 / 10000000],
        B' := 8103 / 20,
        cert := { m := 810, r := 3 / 10, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (221 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (68 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (171 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (83 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 8), .pdd (189 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (629 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (59 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (389 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (103 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (13) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 6), .pdd (831 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (117 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (77 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (203 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 5), .pdd (49 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (77 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (108 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (142 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (92 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (144 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (202 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 4), .pdd (29 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 5), .pdd (27) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((9, 6), .pdd (423 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 254060000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500],
        ds := [2889 / 10000000, 8679 / 5000000, 24637 / 10000000, 4401 / 1250000, 9743 / 2000000, 65469 / 10000000, 21823 / 2500000, 11639 / 1000000, 158941 / 10000000],
        B' := 38759 / 100,
        cert := { m := 775, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (49 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (367 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 11), .pdd (401 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (801 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (177 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 7), .pdd (151 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 8), .pdd (161 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (181 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((8, 4), .pdd (173) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (179) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (190) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (201) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_i2_r5_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w15_2 chain_15_P_i2_r5 = true := by
  decide +kernel

def chain_15_P_i2_r6 : WIntervalChainRat := {
  r := 6,
  X := 330430500 / 2201,
  Dcell := 73429,
  W_lo := 4,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000],
    B' := 11394 / 25,
    cert := { m := 911, r := 13 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 108320000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 1 / 40, 69 / 2000, 1 / 20, 117 / 2000, 147 / 2000, 23 / 250],
        ds := [347 / 5000000, 661 / 2000000, 18687 / 10000000, 24917 / 10000000, 38259 / 10000000, 12753 / 2500000, 9899 / 1250000, 122457 / 10000000],
        B' := 16521 / 40,
        cert := { m := 826, r := 1 / 20, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 10), .pdd (243 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (153 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 8), .pdd (313 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (439 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (579 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (187 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (143 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (401 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .pdd (53 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 6), .pdd (99 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (857 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (131 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (92 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (439 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (76 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (116 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (727 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (137 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (119 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    },
    {
      lamPrev := 363280000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000],
        ds := [1959 / 10000000, 1143 / 625000, 24637 / 10000000, 4401 / 1250000, 9743 / 2000000, 65469 / 10000000, 21823 / 2500000, 11639 / 1000000],
        B' := 76743 / 200,
        cert := { m := 767, r := 43 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (967 / 500) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (33 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 11), .pdd (91 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (178 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (199 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 7), .pdd (121 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 8), .pdd (141 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (161 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (127 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (297 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (169 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((6, 6), .pdd (207 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (251 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (587 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (334 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 5), .pdd (333 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (153 / 2) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (464 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (109) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 4), .pdd (499 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 5), .pdd (115) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 6), .pdd (133) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((8, 7), .pdd (161) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_i2_r6_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w15_2 chain_15_P_i2_r6 = true := by
  decide +kernel

def chain_15_P_i2_r7 : WIntervalChainRat := {
  r := 7,
  X := 53104050000 / 11009,
  Dcell := 1180090,
  W_lo := 4,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000],
    B' := 3549 / 8,
    cert := { m := 887, r := 1 / 4, t := 4 }
  },
  steps := [
    {
      lamPrev := 10745000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 13 / 400, 11 / 250, 227 / 4000, 279 / 4000, 21 / 250],
        ds := [347 / 5000000, 3857 / 5000000, 7099 / 2500000, 18931 / 5000000, 50483 / 10000000, 67311 / 10000000, 22437 / 2500000],
        B' := 3883 / 10,
        cert := { m := 776, r := 3 / 5, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (51 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (27 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (167 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (399 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 8), .pdd (117 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (151 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (373 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (701 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (963 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (62 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((6, 6), .pdd (921 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (69 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (19) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (123 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 5), .pdd (99 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 6), .pdd (17) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 7), .pdd (128 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((7, 8), .pdd (176 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_i2_r7_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w15_2 chain_15_P_i2_r7 = true := by
  decide +kernel

def chain_15_P_i2_r8 : WIntervalChainRat := {
  r := 8,
  X := 407448975000 / 1897,
  Dcell := 27163265,
  W_lo := 4,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000],
    B' := 86071 / 200,
    cert := { m := 860, r := 71 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 946410000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000],
        ds := [1439 / 10000000, 18619 / 10000000, 12413 / 5000000, 4401 / 1250000, 9743 / 2000000, 65773 / 10000000],
        B' := 74267 / 200,
        cert := { m := 742, r := 67 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (251 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 11), .pdd (283 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .pdd (63 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (131 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (151 / 25) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 7), .pdd (813 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 8), .pdd (999 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (59 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (68 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (171 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (211 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (249 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .dmax { m := 792, r := 0, t := 1 }),
        ((6, 6), .pdd (261 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 7), .pdd (169 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 8), .pdd (208 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((6, 9), .pdd (246 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1)
      ]
    }
  ]
}

theorem chain_15_P_i2_r8_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w15_2 chain_15_P_i2_r8 = true := by
  decide +kernel

def chain_15_P_i2_r9 : WIntervalChainRat := {
  r := 9,
  X := 14416259765625 / 34,
  Dcell := 38443359375,
  W_lo := 4,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000],
    B' := 44201 / 100,
    cert := { m := 884, r := 1 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 3209800000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 50, 67 / 2000, 179 / 4000, 227 / 4000],
        ds := [347 / 5000000, 1913 / 1250000, 343 / 125000, 36587 / 10000000, 48783 / 10000000],
        B' := 79291 / 200,
        cert := { m := 792, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (227 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 12), .pdd (13 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((3, 9), .pdd (181 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 10), .pdd (433 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 11), .pdd (101 / 20) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((3, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((4, 7), .pdd (253 / 50) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 8), .pdd (659 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 9), .pdd (817 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 10), .pdd (977 / 100) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((4, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((5, 7), .pdd (107 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 8), .pdd (139 / 10) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 9), .pdd (86 / 5) { m := 802, r := 0, t := 1 } 401 0 0 1),
        ((5, 10), .dmax { m := 792, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 7390600000000000000000000,
      nextRow := {
        Rs := [9 / 800, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000],
        ds := [253 / 500000, 759 / 500000, 2463 / 1000000, 11 / 3125, 4871 / 1000000],
        B' := 38273 / 100,
        cert := { m := 765, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (229 / 100) { m := 792, r := 0, t := 1 } 397 0 0 1),
        ((1, 13), .dmax { m := 792, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 10), .pdd (271 / 50) { m := 792, r := 0, t := 1 } 397 0 0 1),
        ((2, 11), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 792, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 792, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_P_i2_r9_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_P facsBase15
      B_tgt_fifteen_W_P (some B_mid3_fifteen_W_P) caps_15_w15_2 chain_15_P_i2_r9 = true := by
  decide +kernel

private def Wlo_15_P (iv : Fin 3) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | 1 => 9 / 4
  | _ => 4

private def Whi_15_P (iv : Fin 3) : ℚ :=
  match iv.1 with
  | 0 => 9 / 4
  | 1 => 4
  | _ => 15 / 2

private def capsOf_15_P (iv : Fin 3) : List ℚ :=
  match iv.1 with
  | 0 => caps_15_w9_4
  | 1 => caps_15_w4_1
  | _ => caps_15_w15_2

private def chainOf_15_P (iv : Fin 3) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | 0, 0 => chain_15_P_i0_r4
  | 0, 1 => chain_15_P_i0_r5
  | 0, 2 => chain_15_P_i0_r6
  | 0, 3 => chain_15_P_i0_r7
  | 0, 4 => chain_15_P_i0_r8
  | 0, _ => chain_15_P_i0_r9
  | 1, 0 => chain_15_P_i1_r4
  | 1, 1 => chain_15_P_i1_r5
  | 1, 2 => chain_15_P_i1_r6
  | 1, 3 => chain_15_P_i1_r7
  | 1, 4 => chain_15_P_i1_r8
  | 1, _ => chain_15_P_i1_r9
  | _, 0 => chain_15_P_i2_r4
  | _, 1 => chain_15_P_i2_r5
  | _, 2 => chain_15_P_i2_r6
  | _, 3 => chain_15_P_i2_r7
  | _, 4 => chain_15_P_i2_r8
  | _, _ => chain_15_P_i2_r9

private def ivList_15_P : List (Fin 3) := List.finRange 3

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = 15` (`k = 16`):**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_fifteen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 15 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fifteen_W_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 15 ((1 : ℝ) / (15 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 720720 B_tgt_fifteen_W_P primes_fifteen_W_P
    397 16 47 1000 modulus_fifteen_W_P primes_fifteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_fifteen_W_P.toFinset, q) = NQ_fifteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 720720) (hpc.2.2.1.trans mod_fifteen_W_P_eq.symm)
  have hlog_ge : (B_tgt_fifteen_W_P : ℝ) ≤ Real.log ((720720 * NQ_fifteen_W_P : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 15 → ℕ, IsCounterexample v → IsPrimitive v →
      720720 * NQ_fifteen_W_P ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_15_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 15) (M := 128)
    (by omega) hprev
    (D := 720720) (N_Q := NQ_fifteen_W_P) (Q := primes_fifteen_W_P.toFinset) (facs := facsBase15)
    (tab := GcdShiftGen.dmaxTable 15) (Mn := StagedCells.sharpM_15)
    (B_tgt := B_tgt_fifteen_W_P) (B_prior := (some B_mid3_fifteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_15_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_fifteen_W_P_m3 hprev hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_15_ok sharpM_15_bound_staged
    ivList_15_P Wlo_15_P Whi_15_P capsOf_15_P (fun _ => Fin 6) chainOf_15_P
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (9 / 4 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_15_P], by norm_num [Wlo_15_P]; linarith, by norm_num [Whi_15_P]; linarith⟩
    · push Not at h0
      by_cases h1 : w ≤ (4 : ℝ)
      · exact ⟨⟨1, by omega⟩, by simp [ivList_15_P], by norm_num [Wlo_15_P]; linarith, by norm_num [Whi_15_P]; linarith⟩
      · push Not at h1
        exact ⟨⟨2, by omega⟩, by simp [ivList_15_P], by norm_num [Wlo_15_P]; linarith, by norm_num [Whi_15_P]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk <;> interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 15 := by
      have h := rieszDelta_fifteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 15) (r_hi := 9) (by omega) hδ
      scCap15 38443359375 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap15 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap15 r a ≤ (chainOf_15_P iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap15 4 a ≤ 365 := scCap15_P_rowCap_4 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap15 5 a ≤ 5475 := scCap15_P_rowCap_5 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap15 6 a ≤ 73429 := scCap15_P_rowCap_6 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap15 7 a ≤ 1180090 := scCap15_P_rowCap_7 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap15 8 a ≤ 27163265 := scCap15_P_rowCap_8 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap15 9 a ≤ 38443359375 := scCap15_P_rowCap_9 a hra ha_le
          interval_cases ivk <;> exact hrow
      have hr_eq : (chainOf_15_P iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> interval_cases ivk <;> rfl
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 15) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_15_P iv ⟨5, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      have hDc_eq : (chainOf_15_P iv ⟨5, by omega⟩).Dcell = 38443359375 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_15_P ⟨0, hiv⟩ ⟨0, hck⟩ = chain_15_P_i0_r4 from rfl]; dsimp only [chain_15_P_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (1634 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P ⟨0, hiv⟩ ⟨1, hck⟩ = chain_15_P_i0_r5 from rfl]; dsimp only [chain_15_P_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (2509 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P ⟨0, hiv⟩ ⟨2, hck⟩ = chain_15_P_i0_r6 from rfl]; dsimp only [chain_15_P_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (383 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P ⟨0, hiv⟩ ⟨3, hck⟩ = chain_15_P_i0_r7 from rfl]; dsimp only [chain_15_P_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (726 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P ⟨0, hiv⟩ ⟨4, hck⟩ = chain_15_P_i0_r8 from rfl]; dsimp only [chain_15_P_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (1093 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P ⟨0, hiv⟩ ⟨5, hck⟩ = chain_15_P_i0_r9 from rfl]; dsimp only [chain_15_P_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (408 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_15_P ⟨1, hiv⟩ ⟨0, hck⟩ = chain_15_P_i1_r4 from rfl]; dsimp only [chain_15_P_i1_r4]
        exact MultiRankShapeCert.schurW (by omega) (11934 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_15_r4_w9_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P ⟨1, hiv⟩ ⟨1, hck⟩ = chain_15_P_i1_r5 from rfl]; dsimp only [chain_15_P_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (29587 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_15_r5_w9_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P ⟨1, hiv⟩ ⟨2, hck⟩ = chain_15_P_i1_r6 from rfl]; dsimp only [chain_15_P_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (383 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P ⟨1, hiv⟩ ⟨3, hck⟩ = chain_15_P_i1_r7 from rfl]; dsimp only [chain_15_P_i1_r7]
        exact MultiRankShapeCert.schurW (by omega) (726 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P ⟨1, hiv⟩ ⟨4, hck⟩ = chain_15_P_i1_r8 from rfl]; dsimp only [chain_15_P_i1_r8]
        exact MultiRankShapeCert.schurW (by omega) (1093 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P ⟨1, hiv⟩ ⟨5, hck⟩ = chain_15_P_i1_r9 from rfl]; dsimp only [chain_15_P_i1_r9]
        exact MultiRankShapeCert.schurW (by omega) (408 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_15_P ⟨2, hiv⟩ ⟨0, hck⟩ = chain_15_P_i2_r4 from rfl]; dsimp only [chain_15_P_i2_r4]
        exact MultiRankShapeCert.directW (by omega) (35189 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_15_r4_w4_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P ⟨2, hiv⟩ ⟨1, hck⟩ = chain_15_P_i2_r5 from rfl]; dsimp only [chain_15_P_i2_r5]
        exact MultiRankShapeCert.directW (by omega) (88007 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_15_r5_w4_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P ⟨2, hiv⟩ ⟨2, hck⟩ = chain_15_P_i2_r6 from rfl]; dsimp only [chain_15_P_i2_r6]
        exact MultiRankShapeCert.directW (by omega) (2201 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_15_r6_w4_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P ⟨2, hiv⟩ ⟨3, hck⟩ = chain_15_P_i2_r7 from rfl]; dsimp only [chain_15_P_i2_r7]
        exact MultiRankShapeCert.directW (by omega) (11009 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_15_r7_w4_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P ⟨2, hiv⟩ ⟨4, hck⟩ = chain_15_P_i2_r8 from rfl]; dsimp only [chain_15_P_i2_r8]
        exact MultiRankShapeCert.directW (by omega) (5691 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_15_r8_w4_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_P ⟨2, hiv⟩ ⟨5, hck⟩ = chain_15_P_i2_r9 from rfl]; dsimp only [chain_15_P_i2_r9]
        exact MultiRankShapeCert.schurW (by omega) (408 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_15_w9_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_15_P, caps_15_w9_4] using hRle) (by simpa [capsOf_15_P, caps_15_w9_4] using hcap_ne) s hs
      simpa [Whi_15_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_15_w4_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_15_P, caps_15_w4_1] using hRle) (by simpa [capsOf_15_P, caps_15_w4_1] using hcap_ne) s hs
      simpa [Whi_15_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_15_w15_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_15_P, caps_15_w15_2] using hRle) (by simpa [capsOf_15_P, caps_15_w15_2] using hcap_ne) s hs
      simpa [Whi_15_P] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_15_P_i0_r4_ok
      · exact chain_15_P_i0_r5_ok
      · exact chain_15_P_i0_r6_ok
      · exact chain_15_P_i0_r7_ok
      · exact chain_15_P_i0_r8_ok
      · exact chain_15_P_i0_r9_ok
    · interval_cases ck
      · exact chain_15_P_i1_r4_ok
      · exact chain_15_P_i1_r5_ok
      · exact chain_15_P_i1_r6_ok
      · exact chain_15_P_i1_r7_ok
      · exact chain_15_P_i1_r8_ok
      · exact chain_15_P_i1_r9_ok
    · interval_cases ck
      · exact chain_15_P_i2_r4_ok
      · exact chain_15_P_i2_r5_ok
      · exact chain_15_P_i2_r6_ok
      · exact chain_15_P_i2_r7_ok
      · exact chain_15_P_i2_r8_ok
      · exact chain_15_P_i2_r9_ok

/-! ## §4  Track `G` (`GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15`, `65` primes, `B_tgt = 395.0600`) -/

/-- Combined Track `G` relation-rank partition for `n = 15` (`k = 16`):
merges `GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15` (for cells present in `GenumCapsLow.genumCaps15`,
automatically eliminating `maxg = 0` cells) with `RelationCaps*.rankR_det_le_scCap15` (for all other cells),
plus sharp odd-weight Hadamard overflow `≤ (15) ^ 9` for `R > 9`. -/
private def effCapG_15 (r a : ℕ) : ℕ :=
  match GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 r a with
  | some m => min (scCap15 r a) m
  | none => scCap15 r a

private theorem exists_dual_basis_genum_15
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15)
    {v : Fin 15 → ℕ} (hv : IsCounterexample v) :
    (∃ (r a : ℕ) (h : Fin r → Fin 15 → ℤ),
      4 ≤ r ∧ r ≤ 9 ∧ r + 1 ≤ a ∧ a ≤ 15 ∧ 0 < effCapG_15 r a ∧
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r, ∑ s : Fin 15, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (effCapG_15 r a : ℝ)) ∨
    (∃ (h : Fin 9 → Fin 15 → ℤ),
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin 9, ∑ s : Fin 15, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ ((38443359375 : ℕ) : ℝ)) := by
  classical
  have hv_inj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hδ_lo : (14 : ℝ) / 3 ≤ rieszDelta 15 := by
    have h := rieszDelta_fifteen_ge; push_cast at h; linarith
  have hδ_pos : 0 < rieszDelta 15 := by linarith
  obtain ⟨R, h_raw, _, hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ := exists_greedy_odd_basis v
  have hriesz_orig := riesz_odd_sub_even_gt_delta (by omega : 2 ≤ 15) hv.1 hv.2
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
        (rieszDelta 15 + (l1Weight h : ℝ)) / (2 : ℝ) ^ l1Weight h :=
      Finset.sum_nonneg fun h _ => div_nonneg (by positivity) (by positivity)
    linarith
  let U : Submodule ℚ (Fin 15 → ℚ) := Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k))
  let S : Finset (Fin 15) := Finset.univ.filter fun s : Fin 15 => ∃ k : Fin R, h_raw k s ≠ 0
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
  · by_cases hle : R ≤ 9
    · left
      let emb : Fin S.card ↪o Fin 15 := S.orderEmbOfFin rfl
      let v_sub : Fin S.card → ℕ := fun i => v (emb i)
      let h_sub : Fin R → Fin S.card → ℤ := fun k i => h_raw k (emb i)
      have hraw_zero_out : ∀ (k : Fin R) (s : Fin 15), s ∉ S → h_raw k s = 0 := by
        intro k s hs; by_contra hne; exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨k, hne⟩⟩)
      have hspan_zero_out : ∀ {x : Fin 15 → ℤ}, vecQ x ∈ U → ∀ s ∉ S, x s = 0 := by
        intro x hx s hs
        have hq : vecQ x s = 0 := by
          refine Submodule.span_induction (p := fun y _ => y s = 0) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨k, rfl⟩; simp [vecQ, hraw_zero_out k s hs]
          · simp
          · intro y₁ y₂ _ _ h1 h2; simp [h1, h2]
          · intro c y _ hy; simp [hy]
        exact Int.cast_eq_zero.mp hq
      have hO_zero_out : ∀ {x : Fin 15 → ℤ},
          x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) → ∀ s ∉ S, x s = 0 :=
        fun hx => hspan_zero_out (hh_span _ hx)
      have hext_restrict : ∀ {x : Fin 15 → ℤ}, (∀ s ∉ S, x s = 0) →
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
      have ha_le : S.card ≤ 15 := (Finset.card_le_univ S).trans (by simp)
      -- First obtain `scCap` bound via support restriction
      have hodd_sum_eq :
          ∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 15 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
          ∑ y ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 15 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y := by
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
            (rieszDelta 15 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y ≤
          ∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
            (rieszDelta 15 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
        let imgE := ((ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))).image (extendFromSupport S rfl)
        have hsubE : imgE ⊆ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨hext_mem_ter.mp hy.1, ?_, by rw [extendFromSupport_l1Weight]; exact hy.2.2⟩
          intro h0; apply hy.2.1; rw [← hrestrict_ext y, h0]; rfl
        have hEq_img :
            ∑ y ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 15 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y =
            ∑ x ∈ imgE, (rieszDelta 15 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
          rw [Finset.sum_image (fun y₁ _ y₂ _ h => by rw [← hrestrict_ext y₁, ← hrestrict_ext y₂, h])]
          exact Finset.sum_congr rfl fun y _ => by rw [extendFromSupport_l1Weight]
        rw [hEq_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubE fun x _ _ => div_nonneg (by positivity) (by positivity)
      have hriesz_sub :
          rieszDelta 15 <
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
              (rieszDelta 15 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 15 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by linarith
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
      obtain ⟨b_sc, hb_sc_li, hb_sc_v, _, hb_sc_det⟩ := rankR_det_le_scCap15 (by omega) (by omega) hRa ha_le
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
      have hsc_pos : 0 < scCap15 R S.card := by
        have hposR : (0 : ℝ) < (scCap15 R S.card : ℝ) :=
          lt_of_lt_of_le (gramMat_det_pos_of_linearIndependent hb_sc_li) hb_sc_det
        exact_mod_cast hposR
      -- Now combine with `GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 R S.card`!
      cases hopt : GenumCaps.cellMaxg? GenumCapsLow.genumCaps15 R S.card with
      | none =>
        refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
          by omega, hle, hRa, ha_le, by simpa [effCapG_15, hopt] using hsc_pos,
          hext_sc.1, hext_sc.2.1, ?_⟩
        simpa [effCapG_15, hopt] using hext_sc.2.2.2.1.trans_le hb_sc_det
      | some m_g =>
        have hmem := GenumCaps.mem_of_cellMaxg?_eq_some hopt
        have hsupp_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k)))).card = S.card :=
          congrArg Finset.card hS_eq_supp
        obtain ⟨hm_ne0, b_g, hb_g_li, hb_g_v, _, hb_g_det⟩ :=
          hgenum v hv.1 hv_inj hv.2 ⟨R, S.card, m_g⟩ hmem h_raw
            ⟨hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ hsupp_card
        have hm_pos : 0 < m_g := Nat.pos_of_ne_zero hm_ne0
        have heff_pos : 0 < effCapG_15 R S.card := by
          simp only [effCapG_15, hopt]; exact lt_min hsc_pos hm_pos
        by_cases hcmp : scCap15 R S.card ≤ m_g
        · refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
            by omega, hle, hRa, ha_le, heff_pos, hext_sc.1, hext_sc.2.1, ?_⟩
          have hmin : effCapG_15 R S.card = scCap15 R S.card := by
            simp [effCapG_15, hopt, Nat.min_eq_left hcmp]
          rw [hmin]; exact hext_sc.2.2.2.1.trans_le hb_sc_det
        · refine ⟨R, S.card, b_g, by omega, hle, hRa, ha_le, heff_pos, hb_g_li, hb_g_v, ?_⟩
          have hmin : effCapG_15 R S.card = m_g := by
            simp [effCapG_15, hopt, Nat.min_eq_right (Nat.le_of_not_ge hcmp)]
          rw [hmin, ← gramMat_eq_mul_transpose (fun k s => (b_g k s : ℝ))]
          exact hb_g_det
    · right
      let b_tr : Fin 9 → Fin 15 → ℤ := fun k => h_raw ⟨k.1, by omega⟩
      have hb_liQ : LinearIndependent ℚ (fun k : Fin 9 => vecQ (b_tr k)) :=
        hh_li.comp (fun k : Fin 9 => (⟨k.1, by omega⟩ : Fin R))
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      have hb_liR : LinearIndependent ℝ (fun k : Fin 9 => vecR (b_tr k)) :=
        linearIndependent_real_of_rat hb_liQ
      have hb_v : ∀ k : Fin 9, ∑ s : Fin 15, b_tr k s * (v s : ℤ) = 0 :=
        fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).2
      have hdet_tr : (gramMat (fun k : Fin 9 => vecR (b_tr k))).det ≤ ((38443359375 : ℕ) : ℝ) := by
        have hhad := gramMat_det_le_prod_normSq (fun k : Fin 9 => vecR (b_tr k))
        have hterm : ∀ k : Fin 9, normSq (vecR (b_tr k)) ≤ (15 : ℝ) := fun k => by
          have hkO := Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)
          have htern := (mem_ternaryRels.mp hkO.1).1
          have hns_eq : normSq (vecR (b_tr k)) = (l1Weight (b_tr k) : ℝ) := by
            unfold normSq l1Weight vecR
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rcases htern s with hs | hs | hs <;> simp [b_tr, hs]
          rw [hns_eq]
          have hle_n : l1Weight (b_tr k) ≤ 15 := by
            unfold l1Weight
            calc ∑ s : Fin 15, (b_tr k s).natAbs
                ≤ ∑ _s : Fin 15, 1 := Finset.sum_le_sum fun s _ => by
                    rcases htern s with hs | hs | hs <;> simp [b_tr, hs]
              _ = 15 := by simp
          have hodd : l1Weight (b_tr k) % 2 = 1 := Nat.odd_iff.mp hkO.2
          exact_mod_cast (by omega : l1Weight (b_tr k) ≤ 15)
        have hprod : ∏ k : Fin 9, normSq (vecR (b_tr k)) ≤ ((38443359375 : ℕ) : ℝ) := by
          calc ∏ k : Fin 9, normSq (vecR (b_tr k))
              ≤ ∏ _k : Fin 9, (15 : ℝ) :=
                prod_le_prod_nonneg Finset.univ (fun k _ => normSq_nonneg _) (fun k _ => hterm k)
            _ = ((38443359375 : ℕ) : ℝ) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
        exact hhad.trans hprod
      refine ⟨b_tr, hb_liR, hb_v, ?_⟩
      rw [← gramMat_eq_mul_transpose (fun k s => (b_tr k s : ℝ))]
      exact hdet_tr


private theorem effCapG_15_rowCap_4 : ∀ a, 5 ≤ a → a ≤ 15 → effCapG_15 4 a ≤ 225 := by
  decide +kernel
private theorem effCapG_15_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 15 → effCapG_15 5 a ≤ 5475 := by
  decide +kernel
private theorem effCapG_15_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 15 → effCapG_15 6 a ≤ 73429 := by
  decide +kernel
private theorem effCapG_15_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 15 → effCapG_15 7 a ≤ 1180090 := by
  decide +kernel
private theorem effCapG_15_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 15 → effCapG_15 8 a ≤ 27163265 := by
  decide +kernel
private theorem effCapG_15_rowCap_9 : ∀ a, 10 ≤ a → a ≤ 15 → effCapG_15 9 a ≤ 38443359375 := by
  decide +kernel

def B_tgt_fifteen_W_G : ℚ := 19753 / 50
def primes_fifteen_W_G : List ℕ := [
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
  373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461,
  463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 569, 571, 577,
  587
]
def NQ_fifteen_W_G : ℕ := 5297878644247459163405772474466132136281789652891410966148447367130411382631505982496452975054330883490573839843422610272128477696162123868539097061617309803031336579
def modulus_fifteen_W_G : ℕ := 3818287096482028768249808337797230753261011438631897711522508986438230091690178991704843588181157354349326377851951543675328436445177965914533498034248827521240744899216880

theorem primes_fifteen_W_G_primeCert_ok :
    StagedCells.checkPrimeCert 720720 B_tgt_fifteen_W_G primes_fifteen_W_G
      396 32 293 10000 modulus_fifteen_W_G = true := by
  decide +kernel

private theorem mod_fifteen_W_G_eq : 720720 * NQ_fifteen_W_G = modulus_fifteen_W_G := by
  decide +kernel

def B_mid0_fifteen_W_G : ℚ := 448

def chain_15_G_m0_r0 : WIntervalChainRat := {
  r := 0,
  X := 900 / 1133,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
    B' := 12383 / 25,
    cert := { m := 990, r := 16 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 54473000000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 1 / 50, 53 / 2000, 17 / 500, 11 / 250, 109 / 2000, 1 / 16, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [347 / 5000000, 661 / 2000000, 10273 / 10000000, 6849 / 5000000, 2283 / 1250000, 6689 / 2500000, 1427 / 400000, 47567 / 10000000, 10203 / 1000000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 48503 / 100,
        cert := { m := 970, r := 3 / 50, t := 2 }
      },
      closures := [
        ((2, 13), .dmax { m := 896, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 896, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 896, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 896, r := 0, t := 1 }),
        ((5, 9), .pdd (470000) { m := 990, r := 0, t := 1 } 496 0 0 1),
        ((5, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((6, 8), .pdd (3210000) { m := 990, r := 0, t := 1 } 496 0 0 1),
        ((6, 9), .pdd (997000) { m := 990, r := 0, t := 1 } 496 0 0 1),
        ((7, 7), .pdd (31000000) { m := 990, r := 3 / 5, t := 2 } 496 4 17 100),
        ((7, 8), .pdd (6510000) { m := 990, r := 0, t := 1 } 496 0 0 1)
      ]
    },
    {
      lamPrev := 13797000000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 7 / 500, 1 / 50, 53 / 2000, 17 / 500, 11 / 250, 113 / 2000, 69 / 1000, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [347 / 5000000, 3279 / 5000000, 1749 / 2000000, 1511 / 1250000, 4537 / 2500000, 7799 / 2500000, 8797 / 2000000, 58647 / 10000000, 78197 / 10000000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 23989 / 50,
        cert := { m := 959, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 896, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 896, r := 0, t := 1 }),
        ((7, 7), .pdd (9320000) { m := 970, r := 0, t := 1 } 486 0 0 1),
        ((7, 8), .pdd (2290000) { m := 970, r := 0, t := 1 } 486 0 0 1),
        ((8, 6), .pdd (123000000) { m := 970, r := 0, t := 1 } 486 64 151 10000),
        ((8, 7), .pdd (17200000) { m := 970, r := 0, t := 1 } 486 0 0 1)
      ]
    },
    {
      lamPrev := 6857600000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 1 / 50, 53 / 2000, 77 / 2000, 97 / 2000, 113 / 2000, 147 / 2000, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [347 / 5000000, 3279 / 5000000, 1749 / 2000000, 1511 / 1250000, 23871 / 10000000, 31829 / 10000000, 42439 / 10000000, 28293 / 5000000, 9431 / 1250000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 23919 / 50,
        cert := { m := 956, r := 19 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 896, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 896, r := 0, t := 1 }),
        ((5, 8), .pdd (288000) { m := 959, r := 1 / 2, t := 2 } 480 1 2 10),
        ((5, 9), .pdd (107000) { m := 959, r := 0, t := 1 } 480 0 0 1),
        ((5, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((6, 7), .pdd (2320000) { m := 959, r := 1 / 2, t := 2 } 480 1 2 10),
        ((6, 8), .pdd (618000) { m := 959, r := 0, t := 1 } 480 0 0 1),
        ((6, 9), .pdd (230000) { m := 959, r := 0, t := 1 } 480 0 0 1),
        ((8, 6), .pdd (52100000) { m := 959, r := 0, t := 1 } 480 0 0 1),
        ((8, 7), .pdd (8140000) { m := 959, r := 0, t := 1 } 480 0 0 1)
      ]
    },
    {
      lamPrev := 5688800000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 29 / 2000, 1 / 50, 53 / 2000, 1 / 25, 101 / 2000, 113 / 2000, 147 / 2000, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [809 / 10000000, 6509 / 10000000, 8679 / 10000000, 1511 / 1250000, 23871 / 10000000, 31829 / 10000000, 42439 / 10000000, 28293 / 5000000, 9431 / 1250000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 23867 / 50,
        cert := { m := 954, r := 17 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 896, r := 0, t := 1 }),
        ((5, 8), .pdd (236000) { m := 956, r := 7 / 10, t := 2 } 479 2 3 10),
        ((5, 9), .pdd (89400) { m := 956, r := 0, t := 1 } 479 0 0 1),
        ((5, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((6, 7), .pdd (1830000) { m := 956, r := 7 / 10, t := 4 } 479 8 77 1000),
        ((6, 8), .pdd (498000) { m := 956, r := 0, t := 1 } 479 0 0 1),
        ((6, 9), .pdd (189000) { m := 956, r := 0, t := 1 } 479 0 0 1)
      ]
    },
    {
      lamPrev := 4954300000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 29 / 2000, 1 / 50, 53 / 2000, 83 / 2000, 13 / 250, 113 / 2000, 147 / 2000, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [999 / 10000000, 6427 / 10000000, 857 / 1000000, 1511 / 1250000, 23871 / 10000000, 31829 / 10000000, 42439 / 10000000, 28293 / 5000000, 9431 / 1250000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 9519 / 20,
        cert := { m := 951, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 896, r := 0, t := 1 }),
        ((5, 8), .pdd (201000) { m := 954, r := 17 / 25, t := 2 } 478 8 82 1000),
        ((5, 9), .pdd (77000) { m := 954, r := 0, t := 1 } 478 0 0 1),
        ((5, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((6, 7), .pdd (1540000) { m := 954, r := 3 / 5, t := 4 } 478 8 8 100),
        ((6, 8), .pdd (425000) { m := 954, r := 0, t := 1 } 478 0 0 1),
        ((6, 9), .pdd (163000) { m := 954, r := 0, t := 1 } 478 0 0 1)
      ]
    },
    {
      lamPrev := 4114900000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 29 / 2000, 1 / 50, 11 / 400, 43 / 1000, 27 / 500, 57 / 1000, 147 / 2000, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1209 / 10000000, 6337 / 10000000, 169 / 200000, 1781 / 1250000, 23647 / 10000000, 3153 / 1000000, 42041 / 10000000, 11211 / 2000000, 3737 / 500000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 9477 / 20,
        cert := { m := 947, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 896, r := 0, t := 1 }),
        ((4, 9), .pdd (37300) { m := 951, r := 9 / 10, t := 2 } 476 0 0 1),
        ((4, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 896, r := 0, t := 1 }),
        ((5, 8), .pdd (166000) { m := 951, r := 9 / 10, t := 2 } 476 0 0 1),
        ((5, 9), .pdd (64600) { m := 951, r := 0, t := 1 } 476 0 0 1),
        ((5, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((6, 7), .pdd (1220000) { m := 951, r := 9 / 10, t := 4 } 476 1 5 100),
        ((6, 8), .pdd (345000) { m := 951, r := 0, t := 1 } 476 0 0 1),
        ((6, 9), .pdd (134000) { m := 951, r := 0, t := 1 } 476 0 0 1),
        ((7, 6), .pdd (20100000) { m := 951, r := 9 / 10, t := 4 } 476 1 5 100),
        ((7, 7), .pdd (3410000) { m := 951, r := 0, t := 1 } 476 0 0 1),
        ((7, 8), .pdd (965000) { m := 951, r := 0, t := 1 } 476 0 0 1)
      ]
    },
    {
      lamPrev := 3110500000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 1 / 50, 59 / 2000, 11 / 250, 113 / 2000, 121 / 2000, 147 / 2000, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1439 / 10000000, 6239 / 10000000, 8319 / 10000000, 4371 / 2500000, 1457 / 625000, 31083 / 10000000, 8289 / 2000000, 2763 / 500000, 921 / 125000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 23589 / 50,
        cert := { m := 943, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 896, r := 0, t := 1 }),
        ((4, 9), .pdd (28500) { m := 947, r := 7 / 10, t := 2 } 474 1 1 10),
        ((4, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 896, r := 0, t := 1 }),
        ((5, 8), .pdd (131000) { m := 947, r := 0, t := 1 } 474 0 0 1),
        ((5, 9), .pdd (52300) { m := 947, r := 0, t := 1 } 474 0 0 1),
        ((5, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((6, 7), .pdd (884000) { m := 947, r := 0, t := 1 } 474 0 0 1),
        ((6, 8), .pdd (258000) { m := 947, r := 0, t := 1 } 474 0 0 1),
        ((6, 9), .pdd (103000) { m := 947, r := 0, t := 1 } 474 0 0 1),
        ((7, 6), .pdd (13200000) { m := 947, r := 7 / 10, t := 2 } 474 1 15 100),
        ((7, 7), .pdd (2350000) { m := 947, r := 0, t := 1 } 474 0 0 1),
        ((7, 8), .pdd (686000) { m := 947, r := 0, t := 1 } 474 0 0 1)
      ]
    },
    {
      lamPrev := 2359700000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 1 / 50, 63 / 2000, 11 / 250, 113 / 2000, 8 / 125, 147 / 2000, 83 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1439 / 10000000, 6239 / 10000000, 8319 / 10000000, 18729 / 10000000, 24973 / 10000000, 16649 / 5000000, 22199 / 5000000, 29599 / 5000000, 78931 / 10000000, 158451 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 23473 / 50,
        cert := { m := 938, r := 23 / 25, t := 6 }
      },
      closures := [
        ((4, 9), .pdd (22000) { m := 943, r := 1 / 2, t := 2 } 472 1 2 10),
        ((4, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 896, r := 0, t := 1 }),
        ((7, 6), .pdd (8810000) { m := 943, r := 1 / 2, t := 2 } 472 1 2 10),
        ((7, 7), .pdd (1630000) { m := 943, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (493000) { m := 943, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (476000000) { m := 943, r := 1 / 2, t := 2 } 472 1 2 10),
        ((9, 6), .pdd (37700000) { m := 943, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 1731600000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 11 / 500, 17 / 500, 11 / 250, 113 / 2000, 137 / 2000, 147 / 2000, 177 / 2000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1439 / 10000000, 6969 / 10000000, 2737 / 2500000, 51 / 25000, 27201 / 10000000, 9067 / 2500000, 24179 / 5000000, 32239 / 5000000, 5837 / 625000, 124523 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 46391 / 100,
        cert := { m := 927, r := 41 / 50, t := 6 }
      },
      closures := [
        ((3, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 896, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 896, r := 0, t := 1 }),
        ((4, 9), .pdd (16400) { m := 938, r := 9 / 10, t := 4 } 470 2 27 100),
        ((4, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 896, r := 0, t := 1 }),
        ((7, 6), .pdd (5510000) { m := 938, r := 23 / 25, t := 2 } 470 4 13 100),
        ((7, 7), .pdd (1080000) { m := 938, r := 0, t := 1 } 470 0 0 1),
        ((7, 8), .pdd (337000) { m := 938, r := 0, t := 1 } 470 0 0 1),
        ((9, 5), .pdd (267000000) { m := 938, r := 9 / 10, t := 4 } 470 4 13 100),
        ((9, 6), .pdd (22800000) { m := 938, r := 0, t := 1 } 470 0 0 1)
      ]
    },
    {
      lamPrev := 826340000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 31 / 2000, 53 / 2000, 17 / 500, 11 / 250, 113 / 2000, 147 / 2000, 147 / 2000, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1439 / 10000000, 8169 / 10000000, 14899 / 10000000, 9933 / 5000000, 26489 / 10000000, 35319 / 10000000, 11773 / 2500000, 6279 / 1000000, 5837 / 625000, 124523 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 2307 / 5,
        cert := { m := 922, r := 4 / 5, t := 6 }
      },
      closures := [
        ((2, 11), .dmax { m := 896, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 896, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 896, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 896, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 896, r := 0, t := 1 }),
        ((7, 6), .pdd (2260000) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((7, 7), .pdd (496000) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((7, 8), .pdd (169000) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((9, 5), .pdd (81100000) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((9, 6), .pdd (8300000) { m := 927, r := 0, t := 1 } 464 0 0 1)
      ]
    },
    {
      lamPrev := 591470000000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 7 / 400, 53 / 2000, 17 / 500, 23 / 500, 113 / 2000, 147 / 2000, 79 / 1000, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1959 / 10000000, 643 / 625000, 2913 / 2000000, 971 / 500000, 27983 / 10000000, 37311 / 10000000, 49749 / 10000000, 16583 / 2500000, 88443 / 10000000, 4717 / 400000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 45687 / 100,
        cert := { m := 913, r := 37 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 896, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 896, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 896, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 896, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 896, r := 0, t := 1 }),
        ((5, 7), .pdd (108000) { m := 922, r := 4 / 5, t := 4 } 462 4 15 100),
        ((5, 8), .pdd (38200) { m := 922, r := 0, t := 1 } 462 0 0 1),
        ((5, 9), .pdd (17600) { m := 922, r := 0, t := 1 } 462 0 0 1),
        ((5, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((8, 5), .pdd (35200000) { m := 922, r := 4 / 5, t := 4 } 462 32 187 10000),
        ((8, 6), .pdd (3900000) { m := 922, r := 0, t := 1 } 462 0 0 1),
        ((8, 7), .pdd (907000) { m := 922, r := 0, t := 1 } 462 0 0 1)
      ]
    },
    {
      lamPrev := 323200000000000000000000000000,
      nextRow := {
        Rs := [1 / 100, 1 / 50, 53 / 2000, 37 / 1000, 107 / 2000, 1 / 16, 147 / 2000, 91 / 1000, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [3999 / 10000000, 10323 / 10000000, 3441 / 2500000, 20841 / 10000000, 27789 / 10000000, 9263 / 2500000, 49403 / 10000000, 65871 / 10000000, 87829 / 10000000, 58553 / 5000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 4517 / 10,
        cert := { m := 903, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 896, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 896, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 896, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 896, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 896, r := 0, t := 1 }),
        ((4, 8), .pdd (10800) { m := 913, r := 37 / 50, t := 4 } 457 1 1 10),
        ((4, 9), .pdd (5230) { m := 913, r := 0, t := 1 } 457 0 0 1),
        ((4, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 896, r := 0, t := 1 }),
        ((5, 7), .pdd (50700) { m := 913, r := 7 / 10, t := 4 } 457 1 1 10),
        ((5, 8), .pdd (19300) { m := 913, r := 0, t := 1 } 457 0 0 1),
        ((5, 9), .pdd (9360) { m := 913, r := 0, t := 1 } 457 0 0 1),
        ((5, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((6, 6), .pdd (443000) { m := 913, r := 37 / 50, t := 2 } 457 1 1 10),
        ((6, 7), .pdd (114000) { m := 913, r := 0, t := 1 } 457 0 0 1),
        ((6, 8), .pdd (43200) { m := 913, r := 0, t := 1 } 457 0 0 1),
        ((6, 9), .pdd (21000) { m := 913, r := 0, t := 1 } 457 0 0 1),
        ((8, 5), .pdd (11350000) { m := 913, r := 7 / 10, t := 4 } 457 1 13 100),
        ((8, 6), .pdd (1460000) { m := 913, r := 0, t := 1 } 457 0 0 1),
        ((8, 7), .pdd (374000) { m := 913, r := 0, t := 1 } 457 0 0 1)
      ]
    },
    {
      lamPrev := 162230000000000000000000000000,
      nextRow := {
        Rs := [1 / 100, 1 / 50, 53 / 2000, 11 / 250, 227 / 4000, 279 / 4000, 147 / 2000, 97 / 1000, 97 / 1000, 111 / 1000, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [3999 / 10000000, 10323 / 10000000, 3441 / 2500000, 23861 / 10000000, 6363 / 2000000, 2121 / 500000, 56561 / 10000000, 15083 / 2000000, 50277 / 5000000, 16759 / 1250000, 263383 / 10000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 44611 / 100,
        cert := { m := 892, r := 11 / 50, t := 4 }
      },
      closures := [
        ((4, 8), .pdd (5220) { m := 903, r := 0, t := 1 } 452 1 3 10),
        ((4, 9), .pdd (2690) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((4, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 896, r := 0, t := 1 }),
        ((5, 7), .pdd (26100) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((5, 8), .pdd (10800) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((5, 9), .pdd (5550) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((5, 10), .dmax { m := 896, r := 0, t := 1 }),
        ((6, 6), .pdd (180000) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((6, 7), .pdd (51600) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((6, 8), .pdd (21200) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((6, 9), .pdd (10900) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((8, 5), .pdd (4100000) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((8, 6), .pdd (623000) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((8, 7), .pdd (179000) { m := 903, r := 0, t := 1 } 452 0 0 1),
        ((10, 4), .pdd (455000000) { m := 903, r := 2 / 5, t := 4 } 452 4 75 1000),
        ((10, 5), .pdd (19300000) { m := 903, r := 0, t := 1 } 452 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_m0_r0_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_mid0_fifteen_W_G none caps_15_w15_2 chain_15_G_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_fifteen_W_G_m0
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (_hgenum : GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15)
    (hprime_divs : ∀ v : Fin 15 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fifteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 15 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_fifteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 720720 B_tgt_fifteen_W_G primes_fifteen_W_G
    396 32 293 10000 modulus_fifteen_W_G primes_fifteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_fifteen_W_G.toFinset, q) = NQ_fifteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 720720) (hpc.2.2.1.trans mod_fifteen_W_G_eq.symm)
  have hdvd : 720720 * NQ_fifteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_15_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 15) (M := 128)
    (by omega) hprev v hv hprim
    (D := 720720) (N_Q := NQ_fifteen_W_G) (Q := primes_fifteen_W_G.toFinset) (facs := facsBase15)
    (tab := GcdShiftGen.dmaxTable 15) (Mn := StagedCells.sharpM_15)
    (B_mid := B_mid0_fifteen_W_G) (H0 := 1133) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_15_ok hdvd GcdShiftGen.checkDmaxTable_15_ok sharpM_15_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_15_w15_2 chain_15_G_m0_r0
    rfl (by norm_num [chain_15_G_m0_r0]) rfl (by norm_num [chain_15_G_m0_r0])
    (fun k₀ hmax => h0_shape_fifteen_1133 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_15_G_m0_r0, caps_15_w15_2] using rppAllOKWRat_of_checkRatCapsNat caps_15_w15_2_ok j hj1 hjle R hR0
        (by simpa [caps_15_w15_2] using hRle) (by simpa [caps_15_w15_2] using hcap_ne) s hs)
    chain_15_G_m0_r0_ok

def B_mid1_fifteen_W_G : ℚ := 445

def chain_15_G_m1_r0 : WIntervalChainRat := {
  r := 0,
  X := 900 / 1133,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
    B' := 12383 / 25,
    cert := { m := 990, r := 16 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 54473000000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 1 / 50, 53 / 2000, 17 / 500, 11 / 250, 113 / 2000, 13 / 200, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [347 / 5000000, 661 / 2000000, 10273 / 10000000, 6849 / 5000000, 2283 / 1250000, 29857 / 10000000, 3981 / 1000000, 1327 / 250000, 89281 / 10000000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 12089 / 25,
        cert := { m := 967, r := 3 / 25, t := 2 }
      },
      closures := [
        ((2, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((5, 9), .pdd (1600) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 8), .pdd (5000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 9), .pdd (3390) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((7, 7), .pdd (15800) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((7, 8), .pdd (9290) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 6), .pdd (74800) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 7), .pdd (34500) { m := 896, r := 0, t := 1 } 448 0 0 1)
      ]
    },
    {
      lamPrev := 11347000000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 27 / 2000, 1 / 50, 53 / 2000, 79 / 2000, 101 / 2000, 113 / 2000, 147 / 2000, 9 / 112, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [347 / 5000000, 3279 / 5000000, 1749 / 2000000, 1511 / 1250000, 23871 / 10000000, 31829 / 10000000, 42439 / 10000000, 28293 / 5000000, 9431 / 1250000, 175719 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 23919 / 50,
        cert := { m := 956, r := 19 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((5, 8), .pdd (3040) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 9), .pdd (1940) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 7), .pdd (11500) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 8), .pdd (6270) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 9), .pdd (4010) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 6), .pdd (105000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 7), .pdd (44000) { m := 896, r := 0, t := 1 } 448 0 0 1)
      ]
    },
    {
      lamPrev := 5688800000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 1 / 50, 57 / 2000, 11 / 250, 113 / 2000, 123 / 2000, 147 / 2000, 41 / 500, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [347 / 5000000, 3279 / 5000000, 1749 / 2000000, 2061 / 1250000, 12261 / 5000000, 4087 / 1250000, 8719 / 2000000, 58127 / 10000000, 77503 / 10000000, 165051 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 47551 / 100,
        cert := { m := 951, r := 1 / 50, t := 2 }
      },
      closures := [
        ((2, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 9), .pdd (1130) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((5, 8), .pdd (3150) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 9), .pdd (1970) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 7), .pdd (11800) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 8), .pdd (6210) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 9), .pdd (3880) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((7, 6), .pdd (75000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((7, 7), .pdd (30000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((7, 8), .pdd (15800) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((9, 5), .pdd (1240000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((9, 6), .pdd (303000) { m := 896, r := 0, t := 1 } 448 0 0 1)
      ]
    },
    {
      lamPrev := 3881900000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 29 / 2000, 1 / 50, 31 / 1000, 11 / 250, 113 / 2000, 33 / 500, 147 / 2000, 7 / 80, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [809 / 10000000, 6509 / 10000000, 8679 / 10000000, 20749 / 10000000, 13833 / 5000000, 4611 / 1250000, 1537 / 312500, 65579 / 10000000, 1803 / 200000, 25553 / 2000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 11748 / 25,
        cert := { m := 939, r := 21 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 9), .pdd (1120) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((7, 6), .pdd (74600) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((7, 7), .pdd (29200) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((7, 8), .pdd (15100) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((9, 5), .pdd (1234000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((9, 6), .pdd (292000) { m := 896, r := 0, t := 1 } 448 0 0 1)
      ]
    },
    {
      lamPrev := 1841500000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 1 / 50, 17 / 500, 11 / 250, 113 / 2000, 147 / 2000, 147 / 2000, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1439 / 10000000, 6239 / 10000000, 8319 / 10000000, 20749 / 10000000, 13833 / 5000000, 4611 / 1250000, 1537 / 312500, 65579 / 10000000, 5837 / 625000, 124523 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 46617 / 100,
        cert := { m := 932, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 9), .pdd (1220) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((7, 6), .pdd (79400) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((7, 7), .pdd (29600) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((7, 8), .pdd (14800) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((9, 5), .pdd (1320000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((9, 6), .pdd (292000) { m := 896, r := 0, t := 1 } 448 0 0 1)
      ]
    },
    {
      lamPrev := 1116100000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 11 / 500, 17 / 500, 11 / 250, 113 / 2000, 147 / 2000, 19 / 250, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1439 / 10000000, 6969 / 10000000, 2737 / 2500000, 21289 / 10000000, 14193 / 5000000, 37849 / 10000000, 25233 / 5000000, 8411 / 1250000, 44859 / 5000000, 14953 / 1250000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 46291 / 100,
        cert := { m := 925, r := 41 / 50, t := 6 }
      },
      closures := [
        ((3, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((8, 5), .pdd (1250000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 6), .pdd (264000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 7), .pdd (95600) { m := 896, r := 0, t := 1 } 448 0 0 1)
      ]
    },
    {
      lamPrev := 723410000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 49 / 2000, 17 / 500, 47 / 1000, 113 / 2000, 147 / 2000, 33 / 400, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1439 / 10000000, 6969 / 10000000, 7799 / 5000000, 21051 / 10000000, 7017 / 2500000, 1497 / 400000, 499 / 100000, 33267 / 5000000, 11089 / 1250000, 118283 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 9217 / 20,
        cert := { m := 921, r := 7 / 10, t := 4 }
      },
      closures := [
        ((3, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((5, 7), .pdd (11600) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 8), .pdd (5530) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 9), .pdd (3200) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((8, 5), .pdd (1240000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 6), .pdd (254000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 7), .pdd (89400) { m := 896, r := 0, t := 1 } 448 0 0 1)
      ]
    },
    {
      lamPrev := 549420000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 31 / 2000, 53 / 2000, 17 / 500, 99 / 2000, 59 / 1000, 147 / 2000, 87 / 1000, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1439 / 10000000, 8169 / 10000000, 981 / 625000, 20929 / 10000000, 27983 / 10000000, 37311 / 10000000, 49749 / 10000000, 16583 / 2500000, 88443 / 10000000, 4717 / 400000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 45979 / 100,
        cert := { m := 919, r := 29 / 50, t := 4 }
      },
      closures := [
        ((2, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((5, 7), .pdd (11700) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 8), .pdd (5530) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 9), .pdd (3170) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 6), .pdd (74700) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 7), .pdd (25800) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 8), .pdd (12200) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 9), .pdd (7000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 5), .pdd (1240000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 6), .pdd (247000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 7), .pdd (85400) { m := 896, r := 0, t := 1 } 448 0 0 1)
      ]
    },
    {
      lamPrev := 477120000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 33 / 2000, 53 / 2000, 7 / 200, 103 / 2000, 121 / 2000, 147 / 2000, 179 / 2000, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [1689 / 10000000, 9199 / 10000000, 15689 / 10000000, 20919 / 10000000, 6973 / 2500000, 3719 / 1000000, 49587 / 10000000, 16529 / 2500000, 17631 / 2000000, 117541 / 10000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 9157 / 20,
        cert := { m := 915, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 8), .pdd (3050) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((4, 9), .pdd (1740) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((5, 7), .pdd (11500) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 8), .pdd (5400) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 9), .pdd (3080) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 6), .pdd (75300) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 7), .pdd (25800) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 8), .pdd (12100) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 9), .pdd (6920) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 5), .pdd (1233000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 6), .pdd (243000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 7), .pdd (83200) { m := 896, r := 0, t := 1 } 448 0 0 1)
      ]
    },
    {
      lamPrev := 368450000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 9 / 500, 53 / 2000, 37 / 1000, 27 / 500, 8 / 125, 147 / 2000, 187 / 2000, 97 / 1000, 5 / 48, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [2249 / 10000000, 2677 / 2500000, 1891 / 1250000, 20841 / 10000000, 27789 / 10000000, 9263 / 2500000, 49403 / 10000000, 65871 / 10000000, 87829 / 10000000, 58553 / 5000000, 32219 / 1000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 45503 / 100,
        cert := { m := 910, r := 3 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 8), .pdd (3070) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((4, 9), .pdd (1740) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((5, 7), .pdd (11700) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 8), .pdd (5410) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 9), .pdd (3060) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 6), .pdd (75000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 7), .pdd (25300) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 8), .pdd (11700) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 9), .pdd (6630) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 5), .pdd (1250000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 6), .pdd (240000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 7), .pdd (81100) { m := 896, r := 0, t := 1 } 448 0 0 1)
      ]
    },
    {
      lamPrev := 253020000000000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 1 / 50, 53 / 2000, 81 / 2000, 227 / 4000, 69 / 1000, 147 / 2000, 97 / 1000, 97 / 1000, 21 / 200, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [3239 / 10000000, 1331 / 1250000, 7099 / 5000000, 21199 / 10000000, 14133 / 5000000, 4711 / 1250000, 50251 / 10000000, 33501 / 5000000, 89337 / 10000000, 119117 / 10000000, 157609 / 5000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 45209 / 100,
        cert := { m := 904, r := 9 / 50, t := 2 }
      },
      closures := [
        ((1, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 890, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 8), .pdd (3060) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((4, 9), .pdd (1710) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((5, 7), .pdd (12300) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 8), .pdd (5610) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 9), .pdd (3130) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((5, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 6), .pdd (75500) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 7), .pdd (24900) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 8), .pdd (11300) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 9), .pdd (6310) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 5), .pdd (1370000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 6), .pdd (256000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((8, 7), .pdd (84200) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((10, 4), .pdd (134000000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((10, 5), .pdd (7870000) { m := 896, r := 0, t := 1 } 448 0 0 1)
      ]
    },
    {
      lamPrev := 170800000000000000000000000000,
      nextRow := {
        Rs := [1 / 100, 1 / 50, 53 / 2000, 11 / 250, 227 / 4000, 279 / 4000, 147 / 2000, 97 / 1000, 97 / 1000, 113 / 1000, 11 / 80, 3 / 16, 13 / 48, 7 / 16],
        ds := [3999 / 10000000, 10323 / 10000000, 3441 / 2500000, 1239 / 500000, 33041 / 10000000, 8811 / 2000000, 58741 / 10000000, 39161 / 5000000, 10443 / 1000000, 139241 / 10000000, 49093 / 2000000, 129987 / 2000000, 12221 / 80000, 18887 / 40000],
        B' := 8893 / 20,
        cert := { m := 889, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 890, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 8), .pdd (3100) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((4, 9), .pdd (1700) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((4, 10), .dmax { m := 890, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 890, r := 0, t := 1 }),
        ((6, 6), .pdd (87600) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 7), .pdd (28200) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 8), .pdd (12600) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((6, 9), .pdd (6920) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((10, 4), .pdd (134000000) { m := 896, r := 0, t := 1 } 448 0 0 1),
        ((10, 5), .pdd (7480000) { m := 896, r := 0, t := 1 } 448 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_m1_r0_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_mid1_fifteen_W_G (some B_mid0_fifteen_W_G) caps_15_w15_2 chain_15_G_m1_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_fifteen_W_G_m1
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15)
    (hprime_divs : ∀ v : Fin 15 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fifteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 15 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_fifteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 720720 B_tgt_fifteen_W_G primes_fifteen_W_G
    396 32 293 10000 modulus_fifteen_W_G primes_fifteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_fifteen_W_G.toFinset, q) = NQ_fifteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 720720) (hpc.2.2.1.trans mod_fifteen_W_G_eq.symm)
  have hdvd : 720720 * NQ_fifteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_15_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 15) (M := 128)
    (by omega) hprev v hv hprim
    (D := 720720) (N_Q := NQ_fifteen_W_G) (Q := primes_fifteen_W_G.toFinset) (facs := facsBase15)
    (tab := GcdShiftGen.dmaxTable 15) (Mn := StagedCells.sharpM_15)
    (B_mid := B_mid1_fifteen_W_G) (H0 := 1133) (B_prior := (some B_mid0_fifteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_15_ok hdvd GcdShiftGen.checkDmaxTable_15_ok sharpM_15_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_fifteen_W_G_m0 hprev hgenum hprime_divs v hv hprim) (by norm_num)
    caps_15_w15_2 chain_15_G_m1_r0
    rfl (by norm_num [chain_15_G_m1_r0]) rfl (by norm_num [chain_15_G_m1_r0])
    (fun k₀ hmax => h0_shape_fifteen_1133 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_15_G_m1_r0, caps_15_w15_2] using rppAllOKWRat_of_checkRatCapsNat caps_15_w15_2_ok j hj1 hjle R hR0
        (by simpa [caps_15_w15_2] using hRle) (by simpa [caps_15_w15_2] using hcap_ne) s hs)
    chain_15_G_m1_r0_ok

def B_mid2_fifteen_W_G : ℚ := 415

def chain_15_G_m2_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 506250 / 817,
  Dcell := 225,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000],
    B' := 47929 / 100,
    cert := { m := 958, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 1851300000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 3 / 200, 53 / 2000, 3 / 80, 6 / 125, 113 / 2000, 147 / 2000, 9 / 112, 5 / 48],
        ds := [347 / 5000000, 661 / 2000000, 4999 / 10000000, 4497 / 2500000, 4797 / 2000000, 31981 / 10000000, 21321 / 5000000, 7107 / 1250000, 2369 / 312500, 175719 / 10000000],
        B' := 11713 / 25,
        cert := { m := 937, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 11), .pdd (208) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 10), .pdd (497) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 8), .pdd (1990) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1350) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 7), .pdd (7060) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (4170) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (2840) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 7), .pdd (15800) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 8), .pdd (9300) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (52000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (24300) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 440360000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 1 / 50, 63 / 2000, 11 / 250, 113 / 2000, 27 / 400, 147 / 2000, 179 / 2000, 5 / 48],
        ds := [347 / 5000000, 661 / 2000000, 5999 / 5000000, 20749 / 10000000, 13833 / 5000000, 4611 / 1250000, 1537 / 312500, 65579 / 10000000, 5837 / 625000, 124523 / 10000000],
        B' := 45761 / 100,
        cert := { m := 915, r := 11 / 50, t := 4 }
      },
      closures := [
        ((3, 11), .pdd (217) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 9), .pdd (773) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (569) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 8), .pdd (2410) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1560) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 7), .pdd (8600) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (4740) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (3060) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 6), .pdd (40920) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 7), .pdd (17500) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 8), .pdd (9630) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((9, 5), .pdd (586000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((9, 6), .pdd (157000) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 102940000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 21 / 2000, 21 / 1000, 17 / 500, 91 / 2000, 113 / 2000, 147 / 2000, 163 / 2000, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 743 / 2000000, 3307 / 2500000, 10689 / 5000000, 3563 / 1250000, 19003 / 5000000, 2027 / 400000, 67567 / 10000000, 9009 / 1000000, 3003 / 250000],
        B' := 45543 / 100,
        cert := { m := 910, r := 43 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 10), .pdd (369) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 9), .pdd (1060) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (748) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 7), .pdd (7100) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (3660) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (2240) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((7, 6), .pdd (62700) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 7), .pdd (24400) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 8), .pdd (12600) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 5), .pdd (583000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (138000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (53700) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((9, 5), .pdd (975000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((9, 6), .pdd (231000) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 76883000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 23 / 2000, 9 / 400, 17 / 500, 97 / 2000, 29 / 500, 147 / 2000, 43 / 500, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 919 / 2000000, 7479 / 5000000, 21243 / 10000000, 1133 / 400000, 37767 / 10000000, 50357 / 10000000, 67143 / 10000000, 3581 / 400000, 119367 / 10000000],
        B' := 11331 / 25,
        cert := { m := 906, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 10), .pdd (370) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 7), .pdd (7090) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (3600) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (2180) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 6), .pdd (40930) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (15700) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (7960) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (4820) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 5), .pdd (584000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (135000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (51600) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 57449000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 80, 49 / 2000, 71 / 2000, 13 / 250, 123 / 2000, 147 / 2000, 181 / 2000, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 1111 / 2000000, 793 / 500000, 21147 / 10000000, 28197 / 10000000, 37597 / 10000000, 5013 / 1000000, 66841 / 10000000, 44561 / 5000000, 11883 / 1000000],
        B' := 45161 / 100,
        cert := { m := 903, r := 11 / 50, t := 6 }
      },
      closures := [
        ((2, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 10), .pdd (366) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 8), .pdd (1980) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 9), .pdd (1180) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (821) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 7), .pdd (7000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (3510) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (2100) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 6), .pdd (41100) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (15400) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (7740) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (4640) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 5), .pdd (590000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (133000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (49900) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 46258000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 27 / 2000, 51 / 2000, 37 / 1000, 109 / 2000, 8 / 125, 147 / 2000, 189 / 2000, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 3297 / 5000000, 7911 / 5000000, 2637 / 1250000, 28129 / 10000000, 18753 / 5000000, 6251 / 1250000, 33339 / 5000000, 17781 / 2000000, 118541 / 10000000],
        B' := 45047 / 100,
        cert := { m := 900, r := 47 / 50, t := 6 }
      },
      closures := [
        ((2, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 10), .pdd (371) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 8), .pdd (2000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 9), .pdd (1190) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (820) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 7), .pdd (6990) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (3470) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (2060) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 6), .pdd (41600) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (15400) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (7650) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (4550) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 5), .pdd (586000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (129000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (47900) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 39733000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 7 / 500, 53 / 2000, 77 / 2000, 7 / 125, 133 / 2000, 147 / 2000, 97 / 1000, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 893 / 1250000, 15801 / 10000000, 21069 / 10000000, 28093 / 10000000, 18729 / 5000000, 6243 / 1250000, 66593 / 10000000, 88791 / 10000000, 29597 / 2500000],
        B' := 8999 / 20,
        cert := { m := 899, r := 9 / 10, t := 6 }
      },
      closures := [
        ((2, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 10), .pdd (371) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 8), .pdd (1990) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 9), .pdd (1180) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (807) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 7), .pdd (7060) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (3480) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (2060) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 6), .pdd (41000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (15000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (7410) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (4390) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 5), .pdd (590000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (128000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (47200) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 37053000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 53 / 2000, 39 / 1000, 227 / 4000, 27 / 400, 147 / 2000, 97 / 1000, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 3857 / 5000000, 15781 / 10000000, 10521 / 5000000, 3507 / 1250000, 1169 / 312500, 24939 / 5000000, 8313 / 1250000, 2771 / 312500, 11823 / 1000000],
        B' := 8989 / 20,
        cert := { m := 898, r := 9 / 10, t := 6 }
      },
      closures := [
        ((2, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 8), .pdd (2000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 9), .pdd (1180) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (807) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 7), .pdd (7080) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (3480) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (2050) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 6), .pdd (41000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (15000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (7350) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (4340) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 34679000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 29 / 2000, 53 / 2000, 1 / 25, 227 / 4000, 17 / 250, 147 / 2000, 97 / 1000, 97 / 1000, 21 / 200],
        ds := [809 / 10000000, 7599 / 10000000, 16039 / 10000000, 10693 / 5000000, 5703 / 2000000, 1901 / 500000, 25347 / 5000000, 67593 / 10000000, 22531 / 2500000, 60083 / 5000000],
        B' := 11186 / 25,
        cert := { m := 894, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 8), .pdd (1970) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 9), .pdd (1160) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (793) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 6), .pdd (41500) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (15100) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (7400) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (4350) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((10, 4), .pdd (48900000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((10, 5), .pdd (3630000) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 26522000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 29 / 2000, 53 / 2000, 17 / 400, 227 / 4000, 279 / 4000, 147 / 2000, 97 / 1000, 97 / 1000, 221 / 2000],
        ds := [999 / 10000000, 7409 / 10000000, 17797 / 10000000, 2373 / 1000000, 791 / 250000, 42187 / 10000000, 9 / 1600, 75001 / 10000000, 50001 / 5000000, 16667 / 1250000],
        B' := 43981 / 100,
        cert := { m := 879, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 8), .pdd (1980) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 9), .pdd (1150) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (781) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 6), .pdd (44300) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (15800) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (7660) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (4460) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((10, 4), .pdd (48800000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((10, 5), .pdd (3500000) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 9586400000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 29 / 1000, 11 / 250, 227 / 4000, 279 / 4000, 21 / 250, 97 / 1000, 21 / 200, 53 / 400],
        ds := [1439 / 10000000, 6969 / 10000000, 22209 / 10000000, 29613 / 10000000, 7897 / 2000000, 52647 / 10000000, 17549 / 2500000, 18719 / 2000000, 62397 / 5000000, 261223 / 10000000],
        B' := 21043 / 50,
        cert := { m := 841, r := 18 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 9), .pdd (399) { m := 879, r := 3 / 5, t := 4 } 440 4 475 10000),
        ((3, 10), .pdd (281) { m := 879, r := 0, t := 1 } 440 0 0 1),
        ((3, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 8), .pdd (1300) { m := 879, r := 0, t := 1 } 440 0 0 1),
        ((4, 9), .pdd (792) { m := 879, r := 0, t := 1 } 440 0 0 1),
        ((4, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((7, 5), .pdd (199000) { m := 879, r := 0, t := 1 } 440 0 0 1),
        ((7, 6), .pdd (48100) { m := 879, r := 0, t := 1 } 440 0 0 1),
        ((7, 7), .pdd (18900) { m := 879, r := 0, t := 1 } 440 0 0 1),
        ((7, 8), .pdd (9730) { m := 879, r := 0, t := 1 } 440 0 0 1),
        ((9, 4), .pdd (8690000) { m := 879, r := 3 / 5, t := 4 } 440 1 19 100),
        ((9, 5), .pdd (790000) { m := 879, r := 0, t := 1 } 440 0 0 1),
        ((9, 6), .pdd (191000) { m := 879, r := 0, t := 1 } 440 0 0 1),
        ((10, 4), .pdd (10400000) { m := 879, r := 0, t := 1 } 440 0 0 1),
        ((10, 5), .pdd (946000) { m := 879, r := 0, t := 1 } 440 0 0 1)
      ]
    },
    {
      lamPrev := 766240000000000000000000000,
      nextRow := {
        Rs := [1 / 100, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500, 279 / 2000],
        ds := [3999 / 10000000, 2031 / 1250000, 24637 / 10000000, 4401 / 1250000, 9743 / 2000000, 65469 / 10000000, 21823 / 2500000, 11639 / 1000000, 158941 / 10000000, 221427 / 10000000],
        B' := 9943 / 25,
        cert := { m := 795, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 10), .pdd (51 / 2) { m := 841, r := 7 / 10, t := 2 } 421 0 0 1),
        ((2, 11), .pdd (23) { m := 841, r := 0, t := 1 } 421 0 0 1),
        ((2, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 9), .pdd (368 / 5) { m := 841, r := 0, t := 1 } 421 0 0 1),
        ((3, 10), .pdd (307 / 5) { m := 841, r := 0, t := 1 } 421 0 0 1),
        ((3, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 7), .pdd (315) { m := 841, r := 0, t := 1 } 421 0 0 1),
        ((4, 8), .pdd (218) { m := 841, r := 0, t := 1 } 421 0 0 1),
        ((4, 9), .pdd (166) { m := 841, r := 0, t := 1 } 421 0 0 1),
        ((4, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((8, 4), .pdd (62400) { m := 841, r := 0, t := 1 } 421 0 0 1),
        ((8, 5), .pdd (15800) { m := 841, r := 0, t := 1 } 421 0 0 1),
        ((8, 6), .pdd (7090) { m := 841, r := 0, t := 1 } 421 0 0 1),
        ((8, 7), .pdd (4190) { m := 841, r := 0, t := 1 } 421 0 0 1),
        ((9, 4), .pdd (99100) { m := 841, r := 0, t := 1 } 421 0 0 1),
        ((9, 5), .pdd (25200) { m := 841, r := 0, t := 1 } 421 0 0 1),
        ((9, 6), .pdd (11300) { m := 841, r := 0, t := 1 } 421 0 0 1),
        ((10, 3), .pdd (1920000) { m := 841, r := 0, t := 1 } 421 0 0 1),
        ((10, 4), .pdd (143000) { m := 841, r := 0, t := 1 } 421 0 0 1),
        ((10, 5), .pdd (36300) { m := 841, r := 0, t := 1 } 421 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_m2_i0_r4_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_mid2_fifteen_W_G (some B_mid1_fifteen_W_G) caps_15_w15_2 chain_15_G_m2_i0_r4 = true := by
  decide +kernel

def chain_15_G_m2_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 49275000 / 2509,
  Dcell := 5475,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000],
    B' := 4749 / 10,
    cert := { m := 949, r := 4 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 791570000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 9 / 500, 27 / 1000, 81 / 2000, 103 / 2000, 113 / 2000, 147 / 2000, 9 / 112],
        ds := [347 / 5000000, 661 / 2000000, 8959 / 10000000, 8099 / 5000000, 297 / 125000, 31681 / 10000000, 21121 / 5000000, 56323 / 10000000, 37549 / 5000000],
        B' := 46089 / 100,
        cert := { m := 921, r := 39 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 11), .pdd (208) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 9), .pdd (763) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (598) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 8), .pdd (1990) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (1430) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 7), .pdd (7000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (4120) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (2960) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 7), .pdd (18100) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 8), .pdd (10600) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (61200) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (27900) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 122310000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 1 / 50, 17 / 500, 11 / 250, 113 / 2000, 147 / 2000, 147 / 2000, 97 / 1000],
        ds := [347 / 5000000, 661 / 2000000, 5999 / 5000000, 20749 / 10000000, 13833 / 5000000, 4611 / 1250000, 1537 / 312500, 65579 / 10000000, 160253 / 10000000],
        B' := 44659 / 100,
        cert := { m := 893, r := 9 / 50, t := 4 }
      },
      closures := [
        ((3, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 9), .pdd (953) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (706) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 8), .pdd (3180) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (2130) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 7), .pdd (11600) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (6250) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (4200) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 6), .pdd (47200) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 7), .pdd (19100) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 8), .pdd (10300) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((9, 5), .pdd (692000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((9, 6), .pdd (174000) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 18177000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 53 / 2000, 21 / 500, 227 / 4000, 279 / 4000, 147 / 2000, 97 / 1000, 97 / 1000],
        ds := [1439 / 10000000, 6969 / 10000000, 18891 / 10000000, 6297 / 2500000, 6717 / 2000000, 2239 / 500000, 59707 / 10000000, 7961 / 1000000, 106147 / 10000000],
        B' := 21397 / 50,
        cert := { m := 855, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 10), .pdd (450) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 8), .pdd (1970) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 9), .pdd (1240) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (866) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 7), .pdd (7720) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (3800) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (2380) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 6), .pdd (42300) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (15200) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (7510) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (4710) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 5), .pdd (692000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (147000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (52800) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 1512100000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 1 / 50, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500],
        ds := [2889 / 10000000, 3277 / 2500000, 343 / 125000, 36587 / 10000000, 48783 / 10000000, 65469 / 10000000, 21823 / 2500000, 11639 / 1000000, 158941 / 10000000],
        B' := 398,
        cert := { m := 796, r := 0, t := 1 }
      },
      closures := [
        ((1, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 11), .pdd (208 / 5) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((2, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 9), .pdd (133) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((3, 10), .pdd (108) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((3, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 7), .pdd (625) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((4, 8), .pdd (397) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((4, 9), .pdd (301) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((4, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((7, 5), .pdd (25800) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((7, 6), .pdd (9350) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((7, 7), .pdd (4810) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((7, 8), .pdd (3050) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((8, 4), .pdd (251000) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((8, 5), .pdd (44700) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((8, 6), .pdd (16200) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((8, 7), .pdd (8330) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((9, 4), .pdd (399000) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((9, 5), .pdd (71000) { m := 855, r := 0, t := 1 } 428 0 0 1),
        ((9, 6), .pdd (25700) { m := 855, r := 0, t := 1 } 428 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_m2_i0_r5_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_mid2_fifteen_W_G (some B_mid1_fifteen_W_G) caps_15_w15_2 chain_15_G_m2_i0_r5 = true := by
  decide +kernel

def chain_15_G_m2_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 132172200 / 383,
  Dcell := 73429,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000],
    B' := 462,
    cert := { m := 924, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 108320000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 1 / 50, 17 / 500, 11 / 250, 113 / 2000, 73 / 1000, 147 / 2000],
        ds := [347 / 5000000, 661 / 2000000, 5999 / 5000000, 20749 / 10000000, 13833 / 5000000, 4611 / 1250000, 1537 / 312500, 65579 / 10000000],
        B' := 43709 / 100,
        cert := { m := 874, r := 9 / 50, t := 2 }
      },
      closures := [
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 9), .pdd (974) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .pdd (721) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 8), .pdd (3260) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (2180) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 7), .pdd (11100) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (6410) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (4300) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 6), .pdd (41300) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 7), .pdd (18600) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 8), .pdd (10700) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 6), .pdd (119000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((8, 7), .pdd (53800) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    },
    {
      lamPrev := 3906800000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 67 / 2000, 11 / 250, 227 / 4000, 279 / 4000, 21 / 250, 97 / 1000],
        ds := [1439 / 10000000, 8799 / 10000000, 26419 / 10000000, 17613 / 5000000, 46969 / 10000000, 31313 / 5000000, 41751 / 5000000, 13917 / 1250000],
        B' := 39851 / 100,
        cert := { m := 797, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 14), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 11), .pdd (93) { m := 874, r := 0, t := 1 } 438 4 22 100),
        ((2, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 9), .pdd (300) { m := 874, r := 0, t := 1 } 438 1 9 10),
        ((3, 10), .pdd (223) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((3, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 8), .pdd (1020) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((4, 9), .pdd (692) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((4, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 7), .pdd (3590) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((5, 8), .pdd (2110) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((5, 9), .pdd (1420) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 6), .pdd (15300) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((6, 7), .pdd (7100) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((6, 8), .pdd (4160) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((6, 9), .pdd (2810) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((7, 5), .pdd (102000) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((7, 6), .pdd (28300) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((7, 7), .pdd (13100) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((7, 8), .pdd (7690) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((8, 5), .pdd (192000) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((8, 6), .pdd (53000) { m := 874, r := 0, t := 1 } 438 0 0 1),
        ((8, 7), .pdd (24600) { m := 874, r := 0, t := 1 } 438 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_m2_i0_r6_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_mid2_fifteen_W_G (some B_mid1_fifteen_W_G) caps_15_w15_2 chain_15_G_m2_i0_r6 = true := by
  decide +kernel

def chain_15_G_m2_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 885067500 / 121,
  Dcell := 1180090,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000],
    B' := 1787 / 4,
    cert := { m := 893, r := 1 / 2, t := 4 }
  },
  steps := [
    {
      lamPrev := 10745000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 29 / 2000, 53 / 2000, 11 / 250, 227 / 4000, 279 / 4000, 147 / 2000],
        ds := [1439 / 10000000, 6969 / 10000000, 9839 / 5000000, 14501 / 5000000, 3867 / 1000000, 1289 / 250000, 68747 / 10000000],
        B' := 39747 / 100,
        cert := { m := 794, r := 47 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 10), .pdd (504) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((3, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 8), .pdd (2130) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 9), .pdd (1310) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((4, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 7), .pdd (8460) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 8), .pdd (4380) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 9), .pdd (2700) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 6), .pdd (42700) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 7), .pdd (16700) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 8), .pdd (8660) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((6, 9), .pdd (5340) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 6), .pdd (109000) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 7), .pdd (42800) { m := 890, r := 0, t := 1 } 445 0 0 1),
        ((7, 8), .pdd (22200) { m := 890, r := 0, t := 1 } 445 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_m2_i0_r7_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_mid2_fifteen_W_G (some B_mid1_fifteen_W_G) caps_15_w15_2 chain_15_G_m2_i0_r7 = true := by
  decide +kernel

def chain_15_G_m2_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 244469385000 / 1093,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000],
    B' := 21533 / 50,
    cert := { m := 861, r := 8 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 946410000000000000000000000,
      nextRow := {
        Rs := [1 / 100, 1 / 50, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000],
        ds := [3999 / 10000000, 5999 / 5000000, 343 / 125000, 36587 / 10000000, 48783 / 10000000, 65773 / 10000000],
        B' := 18311 / 50,
        cert := { m := 732, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 11), .pdd (117 / 2) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((2, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 9), .pdd (204) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((3, 10), .pdd (158) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((3, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 7), .pdd (1010) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((4, 8), .pdd (641) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((4, 9), .pdd (459) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((4, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 7), .pdd (2130) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((5, 8), .pdd (1350) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((5, 9), .pdd (967) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((6, 6), .pdd (8130) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((6, 7), .pdd (4210) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((6, 8), .pdd (2670) { m := 861, r := 0, t := 1 } 431 0 0 1),
        ((6, 9), .pdd (1910) { m := 861, r := 0, t := 1 } 431 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_m2_i0_r8_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_mid2_fifteen_W_G (some B_mid1_fifteen_W_G) caps_15_w15_2 chain_15_G_m2_i0_r8 = true := by
  decide +kernel

def chain_15_G_m2_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 14416259765625 / 34,
  Dcell := 38443359375,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000],
    B' := 44201 / 100,
    cert := { m := 884, r := 1 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 3209800000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 67 / 2000, 11 / 250, 227 / 4000],
        ds := [1439 / 10000000, 8799 / 10000000, 28797 / 10000000, 9599 / 2500000, 51377 / 10000000],
        B' := 39403 / 100,
        cert := { m := 788, r := 3 / 50, t := 2 }
      },
      closures := [
        ((1, 14), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 11), .pdd (151) { m := 884, r := 0, t := 1 } 443 8 123 1000),
        ((2, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 9), .pdd (550) { m := 884, r := 0, t := 1 } 443 1 9 10),
        ((3, 10), .pdd (382) { m := 884, r := 0, t := 1 } 443 0 0 1),
        ((3, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 8), .pdd (2040) { m := 884, r := 0, t := 1 } 443 0 0 1),
        ((4, 9), .pdd (1270) { m := 884, r := 0, t := 1 } 443 0 0 1),
        ((4, 10), .dmax { m := 830, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 830, r := 0, t := 1 }),
        ((5, 7), .pdd (8000) { m := 884, r := 0, t := 1 } 443 0 0 1),
        ((5, 8), .pdd (4200) { m := 884, r := 0, t := 1 } 443 0 0 1),
        ((5, 9), .pdd (2610) { m := 884, r := 0, t := 1 } 443 0 0 1),
        ((5, 10), .dmax { m := 830, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_G_m2_i0_r9_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_mid2_fifteen_W_G (some B_mid1_fifteen_W_G) caps_15_w15_2 chain_15_G_m2_i0_r9 = true := by
  decide +kernel

private def Wlo_15_G_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_15_G_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 15 / 2

private def capsOf_15_G_m2 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_15_w15_2

private def chainOf_15_G_m2 (iv : Fin 1) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_15_G_m2_i0_r4
  | _, 1 => chain_15_G_m2_i0_r5
  | _, 2 => chain_15_G_m2_i0_r6
  | _, 3 => chain_15_G_m2_i0_r7
  | _, 4 => chain_15_G_m2_i0_r8
  | _, _ => chain_15_G_m2_i0_r9

private def ivList_15_G_m2 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_fifteen_W_G_m2
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15)
    (hprime_divs : ∀ v : Fin 15 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fifteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 15 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_fifteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 720720 B_tgt_fifteen_W_G primes_fifteen_W_G
    396 32 293 10000 modulus_fifteen_W_G primes_fifteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_fifteen_W_G.toFinset, q) = NQ_fifteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 720720) (hpc.2.2.1.trans mod_fifteen_W_G_eq.symm)
  have hdvd : 720720 * NQ_fifteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_15_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 15) (M := 128)
    (by omega) hprev v hv hprim
    (D := 720720) (N_Q := NQ_fifteen_W_G) (Q := primes_fifteen_W_G.toFinset) (facs := facsBase15)
    (tab := GcdShiftGen.dmaxTable 15) (Mn := StagedCells.sharpM_15)
    (B_mid := B_mid2_fifteen_W_G) (B_prior := (some B_mid1_fifteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_15_ok hdvd GcdShiftGen.checkDmaxTable_15_ok sharpM_15_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_fifteen_W_G_m1 hprev hgenum hprime_divs v hv hprim)
    ivList_15_G_m2 Wlo_15_G_m2 Whi_15_G_m2 capsOf_15_G_m2 (fun _ => Fin 6) chainOf_15_G_m2
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_15_G_m2], by norm_num [Wlo_15_G_m2]; linarith, by norm_num [Whi_15_G_m2]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_15 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · have hrow : effCapG_15 4 a ≤ 225 := effCapG_15_rowCap_4 a hra ha_le
        have hr_eq : (chainOf_15_G_m2 iv ⟨0, by omega⟩).r = 4 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_15_G_m2 iv ⟨0, by omega⟩).Dcell = 225 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 4),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 4) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 4) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_15 5 a ≤ 5475 := effCapG_15_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_15_G_m2 iv ⟨1, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_15_G_m2 iv ⟨1, by omega⟩).Dcell = 5475 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_15 6 a ≤ 73429 := effCapG_15_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_15_G_m2 iv ⟨2, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_15_G_m2 iv ⟨2, by omega⟩).Dcell = 73429 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_15 7 a ≤ 1180090 := effCapG_15_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_15_G_m2 iv ⟨3, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_15_G_m2 iv ⟨3, by omega⟩).Dcell = 1180090 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_15 8 a ≤ 27163265 := effCapG_15_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_15_G_m2 iv ⟨4, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_15_G_m2 iv ⟨4, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_15 9 a ≤ 38443359375 := effCapG_15_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_15_G_m2 iv ⟨5, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_15_G_m2 iv ⟨5, by omega⟩).Dcell = 38443359375 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_15_G_m2 iv ⟨5, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_15_G_m2 iv ⟨5, by omega⟩).Dcell = 38443359375 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_15_G_m2 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_15_G_m2_i0_r4 from rfl]; dsimp only [chain_15_G_m2_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (1634 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G_m2 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_15_G_m2_i0_r5 from rfl]; dsimp only [chain_15_G_m2_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (2509 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G_m2 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_15_G_m2_i0_r6 from rfl]; dsimp only [chain_15_G_m2_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (383 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G_m2 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_15_G_m2_i0_r7 from rfl]; dsimp only [chain_15_G_m2_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (726 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G_m2 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_15_G_m2_i0_r8 from rfl]; dsimp only [chain_15_G_m2_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (1093 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G_m2 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_15_G_m2_i0_r9 from rfl]; dsimp only [chain_15_G_m2_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (408 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_15_w15_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_15_G_m2, caps_15_w15_2] using hRle) (by simpa [capsOf_15_G_m2, caps_15_w15_2] using hcap_ne) s hs
      simpa [Whi_15_G_m2] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_15_G_m2_i0_r4_ok
      · exact chain_15_G_m2_i0_r5_ok
      · exact chain_15_G_m2_i0_r6_ok
      · exact chain_15_G_m2_i0_r7_ok
      · exact chain_15_G_m2_i0_r8_ok
      · exact chain_15_G_m2_i0_r9_ok

def B_mid3_fifteen_W_G : ℚ := 397

def chain_15_G_m3_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 506250 / 817,
  Dcell := 225,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000],
    B' := 47929 / 100,
    cert := { m := 958, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 1851300000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 112, 33 / 2000, 53 / 2000, 83 / 2000, 27 / 500, 3 / 50, 147 / 2000, 83 / 1000, 5 / 48],
        ds := [347 / 5000000, 1247 / 5000000, 77 / 100000, 8599 / 5000000, 12831 / 5000000, 34217 / 10000000, 45623 / 10000000, 60831 / 10000000, 20277 / 2500000, 158451 / 10000000],
        B' := 46597 / 100,
        cert := { m := 931, r := 47 / 50, t := 4 }
      },
      closures := [
        ((3, 11), .pdd (103 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 12), .pdd (117 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 10), .pdd (199 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 11), .pdd (23) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 8), .pdd (277 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 9), .pdd (154 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 10), .pdd (349 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 7), .pdd (477 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 8), .pdd (54) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 9), .pdd (603 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 6), .pdd (102) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 7), .pdd (118) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 8), .pdd (133) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 6), .pdd (183) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 7), .pdd (210) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 5), .pdd (327) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 6), .pdd (375) { m := 830, r := 0, t := 1 } 415 0 0 1)
      ]
    },
    {
      lamPrev := 313450000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 9 / 1000, 1 / 50, 17 / 500, 11 / 250, 113 / 2000, 147 / 2000, 159 / 2000, 97 / 1000, 5 / 48],
        ds := [347 / 5000000, 509 / 2000000, 6379 / 5000000, 10731 / 5000000, 3577 / 1250000, 7631 / 2000000, 25437 / 5000000, 67833 / 10000000, 22611 / 2500000, 120593 / 10000000],
        B' := 45833 / 100,
        cert := { m := 916, r := 33 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (141 / 20) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 11), .pdd (129 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((4, 9), .pdd (209 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 10), .pdd (112 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 11), .dmax { m := 794, r := 0, t := 1 }),
        ((5, 8), .pdd (447 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 9), .pdd (467 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 10), .pdd (501 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 7), .pdd (169 / 2) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 8), .pdd (88) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 9), .pdd (92) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 6), .pdd (136) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 7), .pdd (139) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 8), .pdd (145) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 5), .pdd (326) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 6), .pdd (320) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 7), .pdd (328) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 5), .pdd (508) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 6), .pdd (499) { m := 830, r := 0, t := 1 } 415 0 0 1)
      ]
    },
    {
      lamPrev := 113210000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 23 / 1000, 69 / 2000, 103 / 2000, 63 / 1000, 147 / 2000, 193 / 2000, 97 / 1000, 27 / 250],
        ds := [347 / 5000000, 661 / 2000000, 17151 / 10000000, 5717 / 2500000, 30491 / 10000000, 8131 / 2000000, 54207 / 10000000, 18069 / 2500000, 96369 / 10000000, 32123 / 2500000],
        B' := 22541 / 50,
        cert := { m := 901, r := 16 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 794, r := 0, t := 1 }),
        ((3, 10), .pdd (131 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 11), .pdd (71 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((4, 8), .pdd (273 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 9), .pdd (55 / 2) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 10), .pdd (287 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 11), .dmax { m := 794, r := 0, t := 1 }),
        ((5, 7), .pdd (477 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 8), .pdd (237 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 9), .pdd (239 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 10), .pdd (497 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 6), .pdd (102) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 7), .pdd (197 / 2) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 8), .pdd (489 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 9), .pdd (197 / 2) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 5), .pdd (323) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 6), .pdd (290) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 7), .pdd (280) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((10, 4), .pdd (2220) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((10, 5), .pdd (1650) { m := 830, r := 0, t := 1 } 415 0 0 1)
      ]
    },
    {
      lamPrev := 41590000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 3 / 250, 53 / 2000, 87 / 2000, 227 / 4000, 279 / 4000, 2 / 25, 97 / 1000, 39 / 400, 261 / 2000],
        ds := [347 / 5000000, 1013 / 2000000, 19227 / 10000000, 6409 / 2500000, 17091 / 5000000, 5697 / 1250000, 1899 / 312500, 633 / 78125, 108033 / 10000000, 300929 / 10000000],
        B' := 43523 / 100,
        cert := { m := 870, r := 23 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (411 / 50) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((2, 13), .dmax { m := 794, r := 0, t := 1 }),
        ((3, 10), .pdd (147 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 11), .pdd (31 / 2) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((4, 8), .pdd (137 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 9), .pdd (133 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 10), .pdd (269 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 11), .dmax { m := 794, r := 0, t := 1 }),
        ((5, 7), .pdd (293 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 8), .pdd (278 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 9), .pdd (54) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 10), .pdd (273 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 6), .pdd (128) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 7), .pdd (116) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 8), .pdd (110) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 9), .pdd (107) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 5), .pdd (324) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 6), .pdd (267) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 7), .pdd (241) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 8), .pdd (229) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 5), .pdd (539) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 6), .pdd (443) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 7), .pdd (401) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 4), .pdd (2210) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 5), .pdd (1440) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 6), .pdd (1190) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((10, 4), .pdd (2210) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((10, 5), .pdd (1440) { m := 830, r := 0, t := 1 } 415 0 0 1)
      ]
    },
    {
      lamPrev := 5207700000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 33 / 2000, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500, 53 / 400],
        ds := [347 / 5000000, 5097 / 5000000, 12817 / 5000000, 34179 / 10000000, 45573 / 10000000, 12153 / 2000000, 4051 / 500000, 108027 / 10000000, 36009 / 2500000, 192049 / 10000000],
        B' := 20913 / 50,
        cert := { m := 836, r := 13 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (103 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((2, 12), .pdd (52 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((2, 13), .dmax { m := 794, r := 0, t := 1 }),
        ((3, 9), .pdd (104 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 10), .pdd (99 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 11), .pdd (199 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((4, 7), .pdd (303 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 8), .pdd (521 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 9), .pdd (469 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 10), .pdd (447 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 11), .dmax { m := 794, r := 0, t := 1 }),
        ((7, 5), .pdd (856) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 6), .pdd (587) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 7), .pdd (467) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 8), .pdd (401) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 4), .pdd (2980) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 5), .pdd (1480) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 6), .pdd (1020) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 7), .pdd (808) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 4), .pdd (4740) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 5), .pdd (2360) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 6), .pdd (1620) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((10, 4), .pdd (8190) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((10, 5), .pdd (4070) { m := 830, r := 0, t := 1 } 415 0 0 1)
      ]
    },
    {
      lamPrev := 541420000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500, 279 / 2000],
        ds := [1439 / 10000000, 18619 / 10000000, 12413 / 5000000, 4401 / 1250000, 9743 / 2000000, 65469 / 10000000, 21823 / 2500000, 11639 / 1000000, 158941 / 10000000, 221427 / 10000000],
        B' := 4043 / 10,
        cert := { m := 808, r := 3 / 5, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 794, r := 0, t := 1 }),
        ((2, 10), .pdd (149 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((2, 11), .pdd (71 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((2, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 794, r := 0, t := 1 }),
        ((10, 3), .pdd (196000) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((10, 4), .pdd (30200) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((10, 5), .pdd (11200) { m := 830, r := 0, t := 1 } 415 0 0 1)
      ]
    },
    {
      lamPrev := 84249000000000000000000000,
      nextRow := {
        Rs := [21 / 2000, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500, 279 / 2000],
        ds := [4409 / 10000000, 7919 / 5000000, 24637 / 10000000, 4401 / 1250000, 9743 / 2000000, 65469 / 10000000, 21823 / 2500000, 11639 / 1000000, 158941 / 10000000, 221427 / 10000000],
        B' := 19859 / 50,
        cert := { m := 794, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (78 / 25) { m := 808, r := 3 / 5, t := 2 } 405 2 35 100),
        ((1, 13), .dmax { m := 794, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 794, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 32574000000000000000000000,
      nextRow := {
        Rs := [9 / 800, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500, 279 / 2000],
        ds := [253 / 500000, 759 / 500000, 2463 / 1000000, 11 / 3125, 4871 / 1000000, 3273 / 500000, 8729 / 1000000, 11639 / 1000000, 7947 / 500000, 11071 / 500000],
        B' := 39647 / 100,
        cert := { m := 792, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .pdd (2) { m := 794, r := 0, t := 1 } 398 0 0 1),
        ((1, 13), .dmax { m := 794, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 794, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_G_m3_i0_r4_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_mid3_fifteen_W_G (some B_mid2_fifteen_W_G) caps_15_w15_2 chain_15_G_m3_i0_r4 = true := by
  decide +kernel

def chain_15_G_m3_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 49275000 / 2509,
  Dcell := 5475,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000],
    B' := 4749 / 10,
    cert := { m := 949, r := 4 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 791570000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 112, 1 / 50, 59 / 2000, 11 / 250, 113 / 2000, 8 / 125, 147 / 2000, 177 / 2000],
        ds := [347 / 5000000, 1247 / 5000000, 12809 / 10000000, 2351 / 1250000, 5593 / 2000000, 37287 / 10000000, 49717 / 10000000, 6629 / 1000000, 9719 / 1000000],
        B' := 22619 / 50,
        cert := { m := 904, r := 19 / 25, t := 4 }
      },
      closures := [
        ((3, 11), .pdd (51 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 12), .pdd (57 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 9), .pdd (92 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 10), .pdd (106 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 11), .pdd (24) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 8), .pdd (143 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 9), .pdd (337 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 10), .pdd (194 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 7), .pdd (499 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 8), .pdd (563 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 9), .pdd (663 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 6), .pdd (103) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 7), .pdd (115) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 8), .pdd (130) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 6), .pdd (215) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 7), .pdd (241) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 5), .pdd (324) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 6), .pdd (360) { m := 830, r := 0, t := 1 } 415 0 0 1)
      ]
    },
    {
      lamPrev := 39312000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 3 / 250, 53 / 2000, 1 / 25, 227 / 4000, 279 / 4000, 147 / 2000, 97 / 1000, 97 / 1000],
        ds := [347 / 5000000, 1013 / 2000000, 9513 / 5000000, 25369 / 10000000, 16913 / 5000000, 22551 / 5000000, 60137 / 10000000, 80183 / 10000000, 106911 / 10000000],
        B' := 43543 / 100,
        cert := { m := 870, r := 43 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (206 / 25) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((2, 13), .dmax { m := 794, r := 0, t := 1 }),
        ((3, 10), .pdd (147 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 11), .pdd (31 / 2) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((4, 8), .pdd (136 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 9), .pdd (144 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 10), .pdd (152 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 11), .dmax { m := 794, r := 0, t := 1 }),
        ((5, 7), .pdd (50) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 8), .pdd (49) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 9), .pdd (259 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 10), .pdd (547 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 6), .pdd (106) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 7), .pdd (494 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 8), .pdd (484 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 9), .pdd (102) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 6), .pdd (273) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 7), .pdd (253) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 8), .pdd (248) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 5), .pdd (431) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 6), .pdd (368) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 7), .pdd (342) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 5), .pdd (1170) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 6), .pdd (1000) { m := 830, r := 0, t := 1 } 415 0 0 1)
      ]
    },
    {
      lamPrev := 4103000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 9 / 500, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500],
        ds := [347 / 5000000, 1533 / 1250000, 5557 / 2000000, 37047 / 10000000, 12349 / 2500000, 32931 / 5000000, 87817 / 10000000, 11709 / 1000000, 158941 / 10000000],
        B' := 20439 / 50,
        cert := { m := 817, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 11), .pdd (101 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((2, 12), .pdd (51 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((2, 13), .dmax { m := 794, r := 0, t := 1 }),
        ((3, 9), .pdd (211 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 10), .pdd (104 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 11), .pdd (104 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((4, 7), .pdd (277 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 8), .pdd (244 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 9), .pdd (95 / 2) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 10), .pdd (47) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 11), .dmax { m := 794, r := 0, t := 1 }),
        ((7, 5), .pdd (754) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 6), .pdd (528) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 7), .pdd (426) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 8), .pdd (376) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 4), .pdd (2550) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 5), .pdd (1310) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 6), .pdd (915) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 7), .pdd (738) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 4), .pdd (4050) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 5), .pdd (2080) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((9, 6), .pdd (1450) { m := 830, r := 0, t := 1 } 415 0 0 1)
      ]
    },
    {
      lamPrev := 117540000000000000000000000,
      nextRow := {
        Rs := [1 / 100, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500],
        ds := [3999 / 10000000, 2031 / 1250000, 24637 / 10000000, 4401 / 1250000, 9743 / 2000000, 65469 / 10000000, 21823 / 2500000, 11639 / 1000000, 158941 / 10000000],
        B' := 19753 / 50,
        cert := { m := 790, r := 3 / 25, t := 2 }
      },
      closures := [
        ((1, 13), .pdd (108 / 25) { m := 817, r := 0, t := 1 } 409 0 0 1),
        ((1, 14), .dmax { m := 794, r := 0, t := 1 }),
        ((2, 10), .pdd (113 / 10) { m := 817, r := 0, t := 1 } 409 0 0 1),
        ((2, 11), .pdd (11) { m := 817, r := 0, t := 1 } 409 0 0 1),
        ((2, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 794, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_G_m3_i0_r5_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_mid3_fifteen_W_G (some B_mid2_fifteen_W_G) caps_15_w15_2 chain_15_G_m3_i0_r5 = true := by
  decide +kernel

def chain_15_G_m3_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 132172200 / 383,
  Dcell := 73429,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000],
    B' := 462,
    cert := { m := 924, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 108320000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 9 / 400, 17 / 500, 9 / 200, 113 / 2000, 147 / 2000, 81 / 1000],
        ds := [347 / 5000000, 661 / 2000000, 2031 / 1250000, 12557 / 5000000, 16743 / 5000000, 44649 / 10000000, 59533 / 10000000, 39689 / 5000000],
        B' := 8553 / 20,
        cert := { m := 855, r := 3 / 10, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 794, r := 0, t := 1 }),
        ((3, 10), .pdd (66 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 11), .pdd (143 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((4, 9), .pdd (53 / 2) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 10), .pdd (289 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 11), .dmax { m := 794, r := 0, t := 1 }),
        ((5, 7), .pdd (4697 / 100) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 8), .pdd (52) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 9), .pdd (571 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 10), .pdd (311 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 7), .pdd (481 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 8), .pdd (106) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 9), .pdd (117) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 6), .pdd (143) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 7), .pdd (159) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 8), .pdd (175) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 5), .pdd (326) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 6), .pdd (320) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 7), .pdd (355) { m := 830, r := 0, t := 1 } 415 0 0 1)
      ]
    },
    {
      lamPrev := 1110500000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 1 / 50, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000],
        ds := [1439 / 10000000, 7279 / 5000000, 343 / 125000, 36587 / 10000000, 48783 / 10000000, 65469 / 10000000, 21823 / 2500000, 11639 / 1000000],
        B' := 9822 / 25,
        cert := { m := 785, r := 19 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 794, r := 0, t := 1 }),
        ((2, 11), .pdd (127 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((2, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 794, r := 0, t := 1 }),
        ((3, 9), .pdd (152 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 10), .pdd (29) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 11), .dmax { m := 794, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((4, 7), .pdd (827 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 8), .pdd (739 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 9), .pdd (343 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 10), .pdd (327 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 11), .dmax { m := 794, r := 0, t := 1 }),
        ((5, 7), .pdd (174) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 8), .pdd (156) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 9), .pdd (145) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 10), .dmax { m := 794, r := 0, t := 1 }),
        ((6, 6), .pdd (413) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 7), .pdd (344) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 8), .pdd (307) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 9), .pdd (286) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 5), .pdd (1160) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 6), .pdd (765) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 7), .pdd (637) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 8), .pdd (568) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 4), .pdd (4380) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 5), .pdd (2020) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 6), .pdd (1320) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((8, 7), .pdd (1100) { m := 830, r := 0, t := 1 } 415 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_m3_i0_r6_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_mid3_fifteen_W_G (some B_mid2_fifteen_W_G) caps_15_w15_2 chain_15_G_m3_i0_r6 = true := by
  decide +kernel

def chain_15_G_m3_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 885067500 / 121,
  Dcell := 1180090,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000],
    B' := 1787 / 4,
    cert := { m := 893, r := 1 / 2, t := 4 }
  },
  steps := [
    {
      lamPrev := 10745000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 29 / 1000, 11 / 250, 227 / 4000, 279 / 4000, 33 / 400],
        ds := [347 / 5000000, 3857 / 5000000, 25227 / 10000000, 3681 / 1000000, 1227 / 250000, 409 / 62500, 43627 / 5000000],
        B' := 9829 / 25,
        cert := { m := 786, r := 8 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (47 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((2, 13), .dmax { m := 794, r := 0, t := 1 }),
        ((3, 9), .pdd (18) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 10), .pdd (92 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 11), .pdd (94 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((4, 8), .pdd (177 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 9), .pdd (179 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 10), .pdd (73 / 2) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 11), .dmax { m := 794, r := 0, t := 1 }),
        ((5, 7), .pdd (366 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 8), .pdd (364 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 9), .pdd (368 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 10), .dmax { m := 794, r := 0, t := 1 }),
        ((6, 6), .pdd (150) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 7), .pdd (144) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 8), .pdd (144) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 9), .pdd (145) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 5), .pdd (325) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 6), .pdd (290) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 7), .pdd (279) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((7, 8), .pdd (278) { m := 830, r := 0, t := 1 } 415 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_m3_i0_r7_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_mid3_fifteen_W_G (some B_mid2_fifteen_W_G) caps_15_w15_2 chain_15_G_m3_i0_r7 = true := by
  decide +kernel

def chain_15_G_m3_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 244469385000 / 1093,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000],
    B' := 21533 / 50,
    cert := { m := 861, r := 8 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 946410000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 41 / 2000, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000],
        ds := [1439 / 10000000, 1921 / 1250000, 13561 / 5000000, 36163 / 10000000, 9743 / 2000000, 65773 / 10000000],
        B' := 18611 / 50,
        cert := { m := 744, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 794, r := 0, t := 1 }),
        ((2, 10), .pdd (131 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((2, 11), .pdd (127 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((2, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 794, r := 0, t := 1 }),
        ((3, 9), .pdd (31) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 10), .pdd (59 / 2) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 11), .dmax { m := 794, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((4, 7), .pdd (849 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 8), .pdd (151 / 2) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 9), .pdd (70) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 10), .pdd (333 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 11), .dmax { m := 794, r := 0, t := 1 }),
        ((5, 7), .pdd (179) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 8), .pdd (159) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 9), .pdd (148) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 10), .dmax { m := 794, r := 0, t := 1 }),
        ((6, 6), .pdd (426) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 7), .pdd (353) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 8), .pdd (314) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((6, 9), .pdd (291) { m := 830, r := 0, t := 1 } 415 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_m3_i0_r8_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_mid3_fifteen_W_G (some B_mid2_fifteen_W_G) caps_15_w15_2 chain_15_G_m3_i0_r8 = true := by
  decide +kernel

def chain_15_G_m3_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 14416259765625 / 34,
  Dcell := 38443359375,
  W_lo := 1 / 2,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000],
    B' := 44201 / 100,
    cert := { m := 884, r := 1 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 3209800000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 9 / 500, 67 / 2000, 179 / 4000, 227 / 4000],
        ds := [347 / 5000000, 1533 / 1250000, 28179 / 10000000, 9393 / 2500000, 50097 / 10000000],
        B' := 9938 / 25,
        cert := { m := 795, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 11), .pdd (51 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((2, 12), .pdd (103 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((2, 13), .dmax { m := 794, r := 0, t := 1 }),
        ((3, 9), .pdd (43 / 2) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 10), .pdd (106 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 11), .pdd (211 / 10) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((3, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((4, 7), .pdd (264 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 8), .pdd (249 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 9), .pdd (242 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 10), .pdd (239 / 5) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((4, 11), .dmax { m := 794, r := 0, t := 1 }),
        ((5, 7), .pdd (111) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 8), .pdd (105) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 9), .pdd (102) { m := 830, r := 0, t := 1 } 415 0 0 1),
        ((5, 10), .dmax { m := 794, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 8515900000000000000000000,
      nextRow := {
        Rs := [9 / 800, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000],
        ds := [253 / 500000, 759 / 500000, 2463 / 1000000, 11 / 3125, 4871 / 1000000],
        B' := 38273 / 100,
        cert := { m := 765, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (261 / 100) { m := 795, r := 0, t := 1 } 398 0 0 1),
        ((1, 13), .dmax { m := 794, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 794, r := 0, t := 1 }),
        ((2, 10), .pdd (319 / 50) { m := 795, r := 0, t := 1 } 398 0 0 1),
        ((2, 11), .dmax { m := 794, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 794, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 794, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_G_m3_i0_r9_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_mid3_fifteen_W_G (some B_mid2_fifteen_W_G) caps_15_w15_2 chain_15_G_m3_i0_r9 = true := by
  decide +kernel

private def Wlo_15_G_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_15_G_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 15 / 2

private def capsOf_15_G_m3 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_15_w15_2

private def chainOf_15_G_m3 (iv : Fin 1) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_15_G_m3_i0_r4
  | _, 1 => chain_15_G_m3_i0_r5
  | _, 2 => chain_15_G_m3_i0_r6
  | _, 3 => chain_15_G_m3_i0_r7
  | _, 4 => chain_15_G_m3_i0_r8
  | _, _ => chain_15_G_m3_i0_r9

private def ivList_15_G_m3 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_fifteen_W_G_m3
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15)
    (hprime_divs : ∀ v : Fin 15 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fifteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 15 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid3_fifteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 720720 B_tgt_fifteen_W_G primes_fifteen_W_G
    396 32 293 10000 modulus_fifteen_W_G primes_fifteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_fifteen_W_G.toFinset, q) = NQ_fifteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 720720) (hpc.2.2.1.trans mod_fifteen_W_G_eq.symm)
  have hdvd : 720720 * NQ_fifteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_15_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 15) (M := 128)
    (by omega) hprev v hv hprim
    (D := 720720) (N_Q := NQ_fifteen_W_G) (Q := primes_fifteen_W_G.toFinset) (facs := facsBase15)
    (tab := GcdShiftGen.dmaxTable 15) (Mn := StagedCells.sharpM_15)
    (B_mid := B_mid3_fifteen_W_G) (B_prior := (some B_mid2_fifteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_15_ok hdvd GcdShiftGen.checkDmaxTable_15_ok sharpM_15_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_fifteen_W_G_m2 hprev hgenum hprime_divs v hv hprim)
    ivList_15_G_m3 Wlo_15_G_m3 Whi_15_G_m3 capsOf_15_G_m3 (fun _ => Fin 6) chainOf_15_G_m3
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_15_G_m3], by norm_num [Wlo_15_G_m3]; linarith, by norm_num [Whi_15_G_m3]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_15 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · have hrow : effCapG_15 4 a ≤ 225 := effCapG_15_rowCap_4 a hra ha_le
        have hr_eq : (chainOf_15_G_m3 iv ⟨0, by omega⟩).r = 4 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_15_G_m3 iv ⟨0, by omega⟩).Dcell = 225 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 4),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 4) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 4) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_15 5 a ≤ 5475 := effCapG_15_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_15_G_m3 iv ⟨1, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_15_G_m3 iv ⟨1, by omega⟩).Dcell = 5475 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_15 6 a ≤ 73429 := effCapG_15_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_15_G_m3 iv ⟨2, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_15_G_m3 iv ⟨2, by omega⟩).Dcell = 73429 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_15 7 a ≤ 1180090 := effCapG_15_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_15_G_m3 iv ⟨3, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_15_G_m3 iv ⟨3, by omega⟩).Dcell = 1180090 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_15 8 a ≤ 27163265 := effCapG_15_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_15_G_m3 iv ⟨4, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_15_G_m3 iv ⟨4, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_15 9 a ≤ 38443359375 := effCapG_15_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_15_G_m3 iv ⟨5, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_15_G_m3 iv ⟨5, by omega⟩).Dcell = 38443359375 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_15_G_m3 iv ⟨5, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_15_G_m3 iv ⟨5, by omega⟩).Dcell = 38443359375 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_15_G_m3 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_15_G_m3_i0_r4 from rfl]; dsimp only [chain_15_G_m3_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (1634 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G_m3 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_15_G_m3_i0_r5 from rfl]; dsimp only [chain_15_G_m3_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (2509 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G_m3 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_15_G_m3_i0_r6 from rfl]; dsimp only [chain_15_G_m3_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (383 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G_m3 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_15_G_m3_i0_r7 from rfl]; dsimp only [chain_15_G_m3_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (726 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G_m3 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_15_G_m3_i0_r8 from rfl]; dsimp only [chain_15_G_m3_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (1093 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G_m3 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_15_G_m3_i0_r9 from rfl]; dsimp only [chain_15_G_m3_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (408 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_15_w15_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_15_G_m3, caps_15_w15_2] using hRle) (by simpa [capsOf_15_G_m3, caps_15_w15_2] using hcap_ne) s hs
      simpa [Whi_15_G_m3] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_15_G_m3_i0_r4_ok
      · exact chain_15_G_m3_i0_r5_ok
      · exact chain_15_G_m3_i0_r6_ok
      · exact chain_15_G_m3_i0_r7_ok
      · exact chain_15_G_m3_i0_r8_ok
      · exact chain_15_G_m3_i0_r9_ok

def chain_15_G_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 506250 / 817,
  Dcell := 225,
  W_lo := 1 / 2,
  W_hi := 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000],
    B' := 95857 / 200,
    cert := { m := 958, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1851300000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 112, 7 / 400, 11 / 400, 11 / 250, 113 / 2000, 131 / 2000, 147 / 2000, 23 / 250, 5 / 48],
        ds := [347 / 5000000, 1247 / 5000000, 453 / 500000, 8999 / 5000000, 7167 / 2500000, 1529 / 400000, 50967 / 10000000, 67957 / 10000000, 5837 / 625000, 124523 / 10000000],
        B' := 46183 / 100,
        cert := { m := 923, r := 33 / 50, t := 4 }
      },
      closures := [
        ((3, 11), .pdd (17 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .pdd (9 / 4) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (48 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (137 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .pdd (191 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (107 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (16 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .pdd (457 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (251 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (21 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (631 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (279 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (549 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (919 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (617 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (61 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 5), .pdd (18 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 6), .pdd (913 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    },
    {
      lamPrev := 180620000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 11 / 500, 17 / 500, 51 / 1000, 63 / 1000, 147 / 2000, 97 / 1000, 97 / 1000, 23 / 200],
        ds := [347 / 5000000, 661 / 2000000, 7679 / 5000000, 25761 / 10000000, 8587 / 2500000, 22899 / 5000000, 12213 / 2000000, 81421 / 10000000, 54281 / 5000000, 9539 / 625000],
        B' := 44499 / 100,
        cert := { m := 889, r := 49 / 50, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (17 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (441 / 250) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .pdd (58 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 9), .pdd (141 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (94 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (59 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (177 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (122 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .pdd (13 / 2) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 6), .pdd (281 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (239 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (359 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (989 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (291 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (99 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (149 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 5), .pdd (379 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (157 / 20) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (67 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 5), .pdd (103 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 6), .pdd (107 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((10, 4), .pdd (11 / 2) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((10, 5), .pdd (79 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    },
    {
      lamPrev := 19133000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 29 / 1000, 11 / 250, 227 / 4000, 279 / 4000, 339 / 4000, 197 / 2000, 121 / 1000, 53 / 400],
        ds := [347 / 5000000, 3857 / 5000000, 25227 / 10000000, 4291 / 1250000, 45771 / 10000000, 15257 / 2500000, 81371 / 10000000, 21699 / 2000000, 144661 / 10000000, 96441 / 5000000],
        B' := 10506 / 25,
        cert := { m := 840, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (87 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 9), .pdd (191 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (119 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .pdd (297 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 8), .pdd (149 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (189 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (118 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (227 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (613 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (779 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .pdd (971 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 6), .pdd (121 / 20) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (224 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (121 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (77 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 5), .pdd (161 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (11) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (81 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (219 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 4), .pdd (551 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 5), .pdd (59 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (201 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (297 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 4), .pdd (781 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 5), .pdd (167 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 6), .pdd (57 / 2) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((10, 4), .pdd (73 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((10, 5), .pdd (313 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    },
    {
      lamPrev := 705330000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 339 / 4000, 407 / 4000, 121 / 1000, 287 / 2000],
        ds := [1439 / 10000000, 18619 / 10000000, 12413 / 5000000, 4401 / 1250000, 9743 / 2000000, 65773 / 10000000, 9269 / 1000000, 126807 / 10000000, 343 / 20000, 119013 / 5000000],
        B' := 20103 / 50,
        cert := { m := 804, r := 3 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 10), .pdd (101 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 11), .pdd (233 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 12), .pdd (66 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 9), .pdd (429 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (243 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 7), .pdd (371 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 8), .pdd (859 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (967 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((8, 4), .pdd (439 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 5), .pdd (61) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (777 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (468 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((10, 3), .pdd (248 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((10, 4), .pdd (482 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((10, 5), .pdd (134) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    },
    {
      lamPrev := 62495000000000000000000000,
      nextRow := {
        Rs := [9 / 800, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 339 / 4000, 407 / 4000, 121 / 1000, 287 / 2000],
        ds := [253 / 500000, 759 / 500000, 2463 / 1000000, 11 / 3125, 4871 / 1000000, 6577 / 1000000, 9269 / 1000000, 317 / 25000, 343 / 20000, 11901 / 500000],
        B' := 15769 / 40,
        cert := { m := 788, r := 9 / 20, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (171 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((1, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 790, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_G_i0_r4_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_tgt_fifteen_W_G (some B_mid3_fifteen_W_G) caps_15_w4_1 chain_15_G_i0_r4 = true := by
  decide +kernel

def chain_15_G_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 49275000 / 2509,
  Dcell := 5475,
  W_lo := 1 / 2,
  W_hi := 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000],
    B' := 94979 / 200,
    cert := { m := 949, r := 79 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 791570000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 112, 1 / 50, 63 / 2000, 11 / 250, 113 / 2000, 7 / 100, 147 / 2000, 97 / 1000],
        ds := [347 / 5000000, 1247 / 5000000, 12809 / 10000000, 20749 / 10000000, 13833 / 5000000, 4611 / 1250000, 1537 / 312500, 65579 / 10000000, 160253 / 10000000],
        B' := 44821 / 100,
        cert := { m := 896, r := 21 / 50, t := 4 }
      },
      closures := [
        ((3, 11), .pdd (179 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .pdd (233 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (193 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (14 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .pdd (383 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (61 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (97 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .pdd (141 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (72 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (481 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (763 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (139 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (134 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (447 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (363 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (14) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 5), .pdd (37 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 6), .pdd (909 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    },
    {
      lamPrev := 22563000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 53 / 2000, 11 / 250, 227 / 4000, 279 / 4000, 339 / 4000, 97 / 1000, 59 / 500],
        ds := [347 / 5000000, 3857 / 5000000, 9839 / 5000000, 7223 / 2000000, 24077 / 5000000, 32103 / 5000000, 85609 / 10000000, 57073 / 5000000, 180581 / 10000000],
        B' := 82969 / 200,
        cert := { m := 829, r := 69 / 100, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (83 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 10), .pdd (247 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .pdd (311 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 8), .pdd (61 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (17 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (447 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (89 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (503 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (701 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .pdd (919 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 6), .pdd (457 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (176 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (993 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (69 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 5), .pdd (459 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (413 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (127 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (18) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 5), .pdd (879 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (79 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (122 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 4), .pdd (277 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 5), .pdd (129 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 6), .pdd (116 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    },
    {
      lamPrev := 263770000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 339 / 4000, 407 / 4000, 121 / 1000],
        ds := [2559 / 10000000, 2211 / 1250000, 24637 / 10000000, 4401 / 1250000, 9743 / 2000000, 65773 / 10000000, 9269 / 1000000, 126807 / 10000000, 343 / 20000],
        B' := 39607 / 100,
        cert := { m := 792, r := 7 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (153 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((1, 14), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 10), .pdd (129 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 11), .pdd (291 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 9), .pdd (27 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (311 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 7), .pdd (897 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 8), .pdd (103 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (61 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((8, 4), .pdd (611 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 5), .pdd (397 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (969 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (113) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 4), .pdd (949 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 5), .pdd (123) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 6), .pdd (150) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    },
    {
      lamPrev := 21591000000000000000000000,
      nextRow := {
        Rs := [9 / 800, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 339 / 4000, 407 / 4000, 121 / 1000],
        ds := [253 / 500000, 759 / 500000, 2463 / 1000000, 11 / 3125, 4871 / 1000000, 6577 / 1000000, 9269 / 1000000, 317 / 25000, 343 / 20000],
        B' := 39211 / 100,
        cert := { m := 784, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (49 / 25) { m := 792, r := 0, t := 1 } 397 0 0 1),
        ((1, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 790, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_G_i0_r5_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_tgt_fifteen_W_G (some B_mid3_fifteen_W_G) caps_15_w4_1 chain_15_G_i0_r5 = true := by
  decide +kernel

def chain_15_G_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 132172200 / 383,
  Dcell := 73429,
  W_lo := 1 / 2,
  W_hi := 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000],
    B' := 462,
    cert := { m := 924, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 108320000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 3 / 125, 17 / 500, 49 / 1000, 23 / 400, 147 / 2000, 91 / 1000],
        ds := [347 / 5000000, 661 / 2000000, 181 / 100000, 12067 / 5000000, 36857 / 10000000, 49143 / 10000000, 83831 / 10000000, 57569 / 5000000],
        B' := 84069 / 200,
        cert := { m := 840, r := 69 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 10), .pdd (9 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .pdd (117 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 9), .pdd (61 / 20) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (419 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (117 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (383 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (283 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .pdd (389 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 6), .pdd (141 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (134 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (877 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (13) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (241 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (917 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (15) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 5), .pdd (179 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (389 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (74 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    },
    {
      lamPrev := 419210000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 339 / 4000, 407 / 4000],
        ds := [1439 / 10000000, 18619 / 10000000, 12413 / 5000000, 4401 / 1250000, 9743 / 2000000, 65773 / 10000000, 9269 / 1000000, 126807 / 10000000],
        B' := 7819 / 20,
        cert := { m := 781, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 10), .pdd (113 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 11), .pdd (129 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 9), .pdd (93 / 20) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (136 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 7), .pdd (69 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 8), .pdd (87 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (21 / 2) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (29 / 2) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (183 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (221 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .dmax { m := 790, r := 0, t := 1 }),
        ((6, 6), .pdd (213 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (287 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (181 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (437 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 5), .pdd (289 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (193 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (519 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (131 / 2) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 4), .pdd (329 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 5), .pdd (242 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (647 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (87) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_i0_r6_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_tgt_fifteen_W_G (some B_mid3_fifteen_W_G) caps_15_w4_1 chain_15_G_i0_r6 = true := by
  decide +kernel

def chain_15_G_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 885067500 / 121,
  Dcell := 1180090,
  W_lo := 1 / 2,
  W_hi := 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000],
    B' := 1787 / 4,
    cert := { m := 893, r := 1 / 2, t := 4 }
  },
  steps := [
    {
      lamPrev := 10745000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 63 / 2000, 11 / 250, 227 / 4000, 279 / 4000, 339 / 4000],
        ds := [347 / 5000000, 3857 / 5000000, 28723 / 10000000, 19149 / 5000000, 6383 / 1250000, 34043 / 5000000, 9269 / 1000000],
        B' := 9771 / 25,
        cert := { m := 781, r := 17 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (48 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 9), .pdd (19 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (49 / 20) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .pdd (151 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 8), .pdd (151 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (411 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (53 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (423 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (623 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (847 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .dmax { m := 790, r := 0, t := 1 }),
        ((6, 6), .pdd (253 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (209 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (123 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (167 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 5), .pdd (463 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (229 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (151 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (111 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_i0_r7_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_tgt_fifteen_W_G (some B_mid3_fifteen_W_G) caps_15_w4_1 chain_15_G_i0_r7 = true := by
  decide +kernel

def chain_15_G_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 244469385000 / 1093,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000],
    B' := 86131 / 200,
    cert := { m := 861, r := 31 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 946410000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000],
        ds := [1439 / 10000000, 18619 / 10000000, 12413 / 5000000, 4401 / 1250000, 9743 / 2000000, 65773 / 10000000],
        B' := 9291 / 25,
        cert := { m := 743, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 10), .pdd (89 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 11), .pdd (52 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 12), .pdd (119 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 9), .pdd (357 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (429 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 7), .pdd (491 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 8), .pdd (323 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (161 / 20) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (967 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (103 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (68 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (17) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .dmax { m := 790, r := 0, t := 1 }),
        ((6, 6), .pdd (72 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (102 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (269 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (67 / 2) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_i0_r8_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_tgt_fifteen_W_G (some B_mid3_fifteen_W_G) caps_15_w4_1 chain_15_G_i0_r8 = true := by
  decide +kernel

def chain_15_G_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 14416259765625 / 34,
  Dcell := 38443359375,
  W_lo := 1 / 2,
  W_hi := 4,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000],
    B' := 44201 / 100,
    cert := { m := 884, r := 1 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 3209800000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 50, 67 / 2000, 179 / 4000, 227 / 4000],
        ds := [347 / 5000000, 1913 / 1250000, 343 / 125000, 36587 / 10000000, 48783 / 10000000],
        B' := 79291 / 200,
        cert := { m := 792, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (833 / 500) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 12), .pdd (49 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 9), .pdd (247 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (307 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .pdd (37 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 7), .pdd (61 / 20) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 8), .pdd (213 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (139 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (693 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (643 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (449 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (117 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .dmax { m := 790, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 7390600000000000000000000,
      nextRow := {
        Rs := [9 / 800, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000],
        ds := [253 / 500000, 759 / 500000, 2463 / 1000000, 11 / 3125, 4871 / 1000000],
        B' := 38273 / 100,
        cert := { m := 765, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (123 / 50) { m := 792, r := 0, t := 1 } 397 0 0 1),
        ((1, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 10), .pdd (591 / 100) { m := 792, r := 0, t := 1 } 397 0 0 1),
        ((2, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_G_i0_r9_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_tgt_fifteen_W_G (some B_mid3_fifteen_W_G) caps_15_w4_1 chain_15_G_i0_r9 = true := by
  decide +kernel

def chain_15_G_i1_r4 : WIntervalChainRat := {
  r := 4,
  X := 4050000 / 35189,
  Dcell := 225,
  W_lo := 4,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112, 5 / 48],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000, 175719 / 10000000],
    B' := 93331 / 200,
    cert := { m := 933, r := 31 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 1851300000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 112, 7 / 400, 11 / 400, 11 / 250, 113 / 2000, 131 / 2000, 147 / 2000, 23 / 250, 5 / 48],
        ds := [347 / 5000000, 1247 / 5000000, 453 / 500000, 8999 / 5000000, 7167 / 2500000, 1529 / 400000, 50967 / 10000000, 67957 / 10000000, 5837 / 625000, 124523 / 10000000],
        B' := 89841 / 200,
        cert := { m := 898, r := 41 / 100, t := 4 }
      },
      closures := [
        ((3, 11), .pdd (17 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .pdd (9 / 4) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (48 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (137 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .pdd (191 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (107 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (16 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .pdd (457 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (251 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (21 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (631 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (279 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (549 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (919 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (617 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (61 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 5), .pdd (18 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 6), .pdd (913 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    },
    {
      lamPrev := 180620000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 11 / 500, 17 / 500, 51 / 1000, 63 / 1000, 147 / 2000, 97 / 1000, 97 / 1000, 23 / 200],
        ds := [347 / 5000000, 661 / 2000000, 7679 / 5000000, 25761 / 10000000, 8587 / 2500000, 22899 / 5000000, 12213 / 2000000, 81421 / 10000000, 54281 / 5000000, 9539 / 625000],
        B' := 86473 / 200,
        cert := { m := 864, r := 73 / 100, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (17 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (441 / 250) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .pdd (58 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 9), .pdd (141 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (94 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (59 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (177 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (122 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .pdd (13 / 2) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 6), .pdd (281 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (239 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (359 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (989 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (291 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (99 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (149 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 5), .pdd (379 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (157 / 20) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (67 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 5), .pdd (103 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 6), .pdd (107 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((10, 4), .pdd (11 / 2) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((10, 5), .pdd (79 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    },
    {
      lamPrev := 19133000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 29 / 1000, 11 / 250, 227 / 4000, 279 / 4000, 21 / 250, 197 / 2000, 59 / 500, 53 / 400],
        ds := [347 / 5000000, 3857 / 5000000, 25227 / 10000000, 4291 / 1250000, 45771 / 10000000, 15257 / 2500000, 81371 / 10000000, 21699 / 2000000, 144661 / 10000000, 96441 / 5000000],
        B' := 40761 / 100,
        cert := { m := 815, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (87 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 9), .pdd (191 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (119 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .pdd (297 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 8), .pdd (149 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (189 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (118 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (227 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (613 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (779 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .pdd (971 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 6), .pdd (121 / 20) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (224 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (121 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (77 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 5), .pdd (329 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (56 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (83 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (112 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 4), .pdd (551 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 5), .pdd (59 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (201 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (297 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 4), .pdd (423 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 5), .pdd (181 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 6), .pdd (154 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((10, 4), .pdd (73 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((10, 5), .pdd (313 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    },
    {
      lamPrev := 705330000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500, 279 / 2000],
        ds := [1439 / 10000000, 18619 / 10000000, 12413 / 5000000, 4401 / 1250000, 9743 / 2000000, 65469 / 10000000, 21823 / 2500000, 11639 / 1000000, 158941 / 10000000, 221427 / 10000000],
        B' := 15667 / 40,
        cert := { m := 783, r := 7 / 20, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 10), .pdd (101 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 11), .pdd (233 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 12), .pdd (66 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 9), .pdd (429 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (243 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 7), .pdd (371 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 8), .pdd (859 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (967 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((8, 4), .pdd (232 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 5), .pdd (129 / 2) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (411 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (99) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((10, 3), .pdd (547 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((10, 4), .pdd (106) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((10, 5), .pdd (148) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_i1_r4_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_tgt_fifteen_W_G (some B_mid3_fifteen_W_G) caps_15_w15_2 chain_15_G_i1_r4 = true := by
  decide +kernel

def chain_15_G_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 492750000 / 88007,
  Dcell := 5475,
  W_lo := 4,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16, 9 / 112],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000, 10203 / 1000000],
    B' := 11637 / 25,
    cert := { m := 930, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 791570000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 112, 1 / 50, 63 / 2000, 11 / 250, 113 / 2000, 7 / 100, 147 / 2000, 97 / 1000],
        ds := [347 / 5000000, 1247 / 5000000, 12809 / 10000000, 20749 / 10000000, 13833 / 5000000, 4611 / 1250000, 1537 / 312500, 65579 / 10000000, 160253 / 10000000],
        B' := 2194 / 5,
        cert := { m := 877, r := 3 / 5, t := 4 }
      },
      closures := [
        ((3, 11), .pdd (179 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .pdd (233 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (193 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (14 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .pdd (383 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (61 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (97 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .pdd (141 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (72 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (481 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (763 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (139 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (134 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (447 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (363 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (14) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 5), .pdd (37 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 6), .pdd (909 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    },
    {
      lamPrev := 22563000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 53 / 2000, 11 / 250, 227 / 4000, 279 / 4000, 21 / 250, 97 / 1000, 59 / 500],
        ds := [347 / 5000000, 3857 / 5000000, 9839 / 5000000, 7223 / 2000000, 24077 / 5000000, 32103 / 5000000, 85609 / 10000000, 57073 / 5000000, 180581 / 10000000],
        B' := 40543 / 100,
        cert := { m := 810, r := 43 / 50, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (83 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 10), .pdd (247 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .pdd (311 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 8), .pdd (61 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (17 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (447 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (89 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (503 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (701 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .pdd (919 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 6), .pdd (457 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (176 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (993 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (69 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 5), .pdd (469 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (169 / 20) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (13) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (92 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 5), .pdd (879 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (79 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (122 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 4), .pdd (277 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 5), .pdd (129 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((9, 6), .pdd (116 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    },
    {
      lamPrev := 263770000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000, 59 / 500],
        ds := [2559 / 10000000, 2211 / 1250000, 24637 / 10000000, 4401 / 1250000, 9743 / 2000000, 65469 / 10000000, 21823 / 2500000, 11639 / 1000000, 158941 / 10000000],
        B' := 9709 / 25,
        cert := { m := 776, r := 18 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (153 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((1, 14), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 10), .pdd (129 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 11), .pdd (291 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 9), .pdd (27 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (311 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 7), .pdd (897 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 8), .pdd (103 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (61 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((8, 4), .pdd (323 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 5), .pdd (84) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (102) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (120) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_i1_r5_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_tgt_fifteen_W_G (some B_mid3_fifteen_W_G) caps_15_w15_2 chain_15_G_i1_r5 = true := by
  decide +kernel

def chain_15_G_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 330430500 / 2201,
  Dcell := 73429,
  W_lo := 4,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144, 1 / 16],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000, 30861 / 5000000],
    B' := 11394 / 25,
    cert := { m := 911, r := 13 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 108320000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 100, 3 / 125, 17 / 500, 49 / 1000, 23 / 400, 147 / 2000, 91 / 1000],
        ds := [347 / 5000000, 661 / 2000000, 181 / 100000, 12067 / 5000000, 36857 / 10000000, 49143 / 10000000, 83831 / 10000000, 57569 / 5000000],
        B' := 4141 / 10,
        cert := { m := 828, r := 1 / 5, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 10), .pdd (9 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .pdd (117 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 9), .pdd (61 / 20) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (419 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (117 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (383 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (283 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .pdd (389 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 6), .pdd (141 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (134 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (877 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (13) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (241 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (917 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (15) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 5), .pdd (179 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (389 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (74 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    },
    {
      lamPrev := 419210000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000, 21 / 250, 399 / 4000],
        ds := [1439 / 10000000, 18619 / 10000000, 12413 / 5000000, 4401 / 1250000, 9743 / 2000000, 65469 / 10000000, 21823 / 2500000, 11639 / 1000000],
        B' := 77167 / 200,
        cert := { m := 771, r := 67 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 10), .pdd (113 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 11), .pdd (129 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 9), .pdd (93 / 20) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (136 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 7), .pdd (69 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 8), .pdd (87 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (21 / 2) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (29 / 2) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (183 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (221 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .dmax { m := 790, r := 0, t := 1 }),
        ((6, 6), .pdd (213 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (287 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (181 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (437 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 5), .pdd (148 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (79 / 2) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (531 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (669 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 4), .pdd (174 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 5), .pdd (256 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 6), .pdd (342 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((8, 7), .pdd (919 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_i1_r6_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_tgt_fifteen_W_G (some B_mid3_fifteen_W_G) caps_15_w15_2 chain_15_G_i1_r6 = true := by
  decide +kernel

def chain_15_G_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 53104050000 / 11009,
  Dcell := 1180090,
  W_lo := 4,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80, 7 / 144],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000, 38267 / 10000000],
    B' := 3549 / 8,
    cert := { m := 887, r := 1 / 4, t := 4 }
  },
  steps := [
    {
      lamPrev := 10745000000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 29 / 2000, 63 / 2000, 11 / 250, 227 / 4000, 279 / 4000, 21 / 250],
        ds := [347 / 5000000, 3857 / 5000000, 7099 / 2500000, 18931 / 5000000, 50483 / 10000000, 67311 / 10000000, 22437 / 2500000],
        B' := 3883 / 10,
        cert := { m := 776, r := 3 / 5, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (48 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 9), .pdd (19 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (49 / 20) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .pdd (151 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 8), .pdd (151 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (411 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (53 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (423 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (623 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (847 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .dmax { m := 790, r := 0, t := 1 }),
        ((6, 6), .pdd (253 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (209 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (123 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (167 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 5), .pdd (237 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 6), .pdd (234 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 7), .pdd (31 / 2) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((7, 8), .pdd (227 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_i1_r7_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_tgt_fifteen_W_G (some B_mid3_fifteen_W_G) caps_15_w15_2 chain_15_G_i1_r7 = true := by
  decide +kernel

def chain_15_G_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 407448975000 / 1897,
  Dcell := 27163265,
  W_lo := 4,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176, 3 / 80],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000, 5991 / 2500000],
    B' := 86071 / 200,
    cert := { m := 860, r := 71 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 946410000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000, 279 / 4000],
        ds := [1439 / 10000000, 18619 / 10000000, 12413 / 5000000, 4401 / 1250000, 9743 / 2000000, 65773 / 10000000],
        B' := 74267 / 200,
        cert := { m := 742, r := 67 / 100, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 10), .pdd (89 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 11), .pdd (52 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 12), .pdd (119 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 9), .pdd (357 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (429 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 7), .pdd (491 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 8), .pdd (323 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (161 / 20) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (967 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (103 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (68 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (17) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .dmax { m := 790, r := 0, t := 1 }),
        ((6, 6), .pdd (72 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 7), .pdd (102 / 5) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 8), .pdd (269 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((6, 9), .pdd (67 / 2) { m := 794, r := 0, t := 1 } 397 0 0 1)
      ]
    }
  ]
}

theorem chain_15_G_i1_r8_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_tgt_fifteen_W_G (some B_mid3_fifteen_W_G) caps_15_w15_2 chain_15_G_i1_r8 = true := by
  decide +kernel

def chain_15_G_i1_r9 : WIntervalChainRat := {
  r := 9,
  X := 14416259765625 / 34,
  Dcell := 38443359375,
  W_lo := 4,
  W_hi := 15 / 2,
  initRow := {
    Rs := [1 / 240, 1 / 112, 3 / 208, 1 / 48, 5 / 176],
    ds := [347 / 5000000, 1247 / 5000000, 5131 / 10000000, 9039 / 10000000, 373 / 250000],
    B' := 44201 / 100,
    cert := { m := 884, r := 1 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 3209800000000000000000000000,
      nextRow := {
        Rs := [1 / 240, 1 / 50, 67 / 2000, 179 / 4000, 227 / 4000],
        ds := [347 / 5000000, 1913 / 1250000, 343 / 125000, 36587 / 10000000, 48783 / 10000000],
        B' := 79291 / 200,
        cert := { m := 792, r := 91 / 100, t := 6 }
      },
      closures := [
        ((2, 11), .pdd (833 / 500) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 12), .pdd (49 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((3, 9), .pdd (247 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 10), .pdd (307 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 11), .pdd (37 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((3, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((4, 7), .pdd (61 / 20) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 8), .pdd (213 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 9), .pdd (139 / 25) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 10), .pdd (693 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((4, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((5, 7), .pdd (643 / 100) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 8), .pdd (449 / 50) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 9), .pdd (117 / 10) { m := 794, r := 0, t := 1 } 397 0 0 1),
        ((5, 10), .dmax { m := 790, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 7390600000000000000000000,
      nextRow := {
        Rs := [9 / 800, 9 / 400, 67 / 2000, 179 / 4000, 227 / 4000],
        ds := [253 / 500000, 759 / 500000, 2463 / 1000000, 11 / 3125, 4871 / 1000000],
        B' := 38273 / 100,
        cert := { m := 765, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 12), .pdd (123 / 50) { m := 792, r := 0, t := 1 } 397 0 0 1),
        ((1, 13), .dmax { m := 790, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 10), .pdd (591 / 100) { m := 792, r := 0, t := 1 } 397 0 0 1),
        ((2, 11), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 790, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 790, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_15_G_i1_r9_ok :
    checkWIntervalChainRat 15 (GcdShiftGen.dmaxTable 15) StagedCells.sharpM_15 NQ_fifteen_W_G facsBase15
      B_tgt_fifteen_W_G (some B_mid3_fifteen_W_G) caps_15_w15_2 chain_15_G_i1_r9 = true := by
  decide +kernel

private def Wlo_15_G (iv : Fin 2) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | _ => 4

private def Whi_15_G (iv : Fin 2) : ℚ :=
  match iv.1 with
  | 0 => 4
  | _ => 15 / 2

private def capsOf_15_G (iv : Fin 2) : List ℚ :=
  match iv.1 with
  | 0 => caps_15_w4_1
  | _ => caps_15_w15_2

private def chainOf_15_G (iv : Fin 2) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | 0, 0 => chain_15_G_i0_r4
  | 0, 1 => chain_15_G_i0_r5
  | 0, 2 => chain_15_G_i0_r6
  | 0, 3 => chain_15_G_i0_r7
  | 0, 4 => chain_15_G_i0_r8
  | 0, _ => chain_15_G_i0_r9
  | _, 0 => chain_15_G_i1_r4
  | _, 1 => chain_15_G_i1_r5
  | _, 2 => chain_15_G_i1_r6
  | _, 3 => chain_15_G_i1_r7
  | _, 4 => chain_15_G_i1_r8
  | _, _ => chain_15_G_i1_r9

private def ivList_15_G : List (Fin 2) := List.finRange 2

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` Endpoint for `n = 15` (`k = 16`):**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15` (Stage 1 `FastGenum` plugs in as a one-liner),
ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_fifteen_multirank_W_G_of_primeDivs
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 15 GenumCapsLow.genumCaps15)
    (hprime_divs : ∀ v : Fin 15 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_fifteen_W_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 15 ((1 : ℝ) / (15 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 720720 B_tgt_fifteen_W_G primes_fifteen_W_G
    396 32 293 10000 modulus_fifteen_W_G primes_fifteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_fifteen_W_G.toFinset, q) = NQ_fifteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 720720) (hpc.2.2.1.trans mod_fifteen_W_G_eq.symm)
  have hlog_ge : (B_tgt_fifteen_W_G : ℝ) ≤ Real.log ((720720 * NQ_fifteen_W_G : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 15 → ℕ, IsCounterexample v → IsPrimitive v →
      720720 * NQ_fifteen_W_G ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_15_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 15) (M := 128)
    (by omega) hprev
    (D := 720720) (N_Q := NQ_fifteen_W_G) (Q := primes_fifteen_W_G.toFinset) (facs := facsBase15)
    (tab := GcdShiftGen.dmaxTable 15) (Mn := StagedCells.sharpM_15)
    (B_tgt := B_tgt_fifteen_W_G) (B_prior := (some B_mid3_fifteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_15_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_fifteen_W_G_m3 hprev hgenum hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_15_ok sharpM_15_bound_staged
    ivList_15_G Wlo_15_G Whi_15_G capsOf_15_G (fun _ => Fin 6) chainOf_15_G
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (4 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_15_G], by norm_num [Wlo_15_G]; linarith, by norm_num [Whi_15_G]; linarith⟩
    · push Not at h0
      exact ⟨⟨1, by omega⟩, by simp [ivList_15_G], by norm_num [Wlo_15_G]; linarith, by norm_num [Whi_15_G]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk <;> interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
    have hpart := exists_dual_basis_genum_15 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · have hrow : effCapG_15 4 a ≤ 225 := effCapG_15_rowCap_4 a hra ha_le
        have hr_eq : (chainOf_15_G iv ⟨0, by omega⟩).r = 4 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_15_G iv ⟨0, by omega⟩).Dcell = 225 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 4),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 4) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 4) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_15 5 a ≤ 5475 := effCapG_15_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_15_G iv ⟨1, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_15_G iv ⟨1, by omega⟩).Dcell = 5475 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_15 6 a ≤ 73429 := effCapG_15_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_15_G iv ⟨2, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_15_G iv ⟨2, by omega⟩).Dcell = 73429 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_15 7 a ≤ 1180090 := effCapG_15_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_15_G iv ⟨3, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_15_G iv ⟨3, by omega⟩).Dcell = 1180090 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_15 8 a ≤ 27163265 := effCapG_15_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_15_G iv ⟨4, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_15_G iv ⟨4, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_15 9 a ≤ 38443359375 := effCapG_15_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_15_G iv ⟨5, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_15_G iv ⟨5, by omega⟩).Dcell = 38443359375 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_15_G iv ⟨5, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      have hDc_eq : (chainOf_15_G iv ⟨5, by omega⟩).Dcell = 38443359375 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 15) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 15) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_15_G ⟨0, hiv⟩ ⟨0, hck⟩ = chain_15_G_i0_r4 from rfl]; dsimp only [chain_15_G_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (1634 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G ⟨0, hiv⟩ ⟨1, hck⟩ = chain_15_G_i0_r5 from rfl]; dsimp only [chain_15_G_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (2509 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G ⟨0, hiv⟩ ⟨2, hck⟩ = chain_15_G_i0_r6 from rfl]; dsimp only [chain_15_G_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (383 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G ⟨0, hiv⟩ ⟨3, hck⟩ = chain_15_G_i0_r7 from rfl]; dsimp only [chain_15_G_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (726 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G ⟨0, hiv⟩ ⟨4, hck⟩ = chain_15_G_i0_r8 from rfl]; dsimp only [chain_15_G_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (1093 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G ⟨0, hiv⟩ ⟨5, hck⟩ = chain_15_G_i0_r9 from rfl]; dsimp only [chain_15_G_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (408 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_15_G ⟨1, hiv⟩ ⟨0, hck⟩ = chain_15_G_i1_r4 from rfl]; dsimp only [chain_15_G_i1_r4]
        exact MultiRankShapeCert.directW (by omega) (35189 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_15_r4_w4_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G ⟨1, hiv⟩ ⟨1, hck⟩ = chain_15_G_i1_r5 from rfl]; dsimp only [chain_15_G_i1_r5]
        exact MultiRankShapeCert.directW (by omega) (88007 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_15_r5_w4_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G ⟨1, hiv⟩ ⟨2, hck⟩ = chain_15_G_i1_r6 from rfl]; dsimp only [chain_15_G_i1_r6]
        exact MultiRankShapeCert.directW (by omega) (2201 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_15_r6_w4_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G ⟨1, hiv⟩ ⟨3, hck⟩ = chain_15_G_i1_r7 from rfl]; dsimp only [chain_15_G_i1_r7]
        exact MultiRankShapeCert.directW (by omega) (11009 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_15_r7_w4_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G ⟨1, hiv⟩ ⟨4, hck⟩ = chain_15_G_i1_r8 from rfl]; dsimp only [chain_15_G_i1_r8]
        exact MultiRankShapeCert.directW (by omega) (5691 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_15_r8_w4_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_15_G ⟨1, hiv⟩ ⟨5, hck⟩ = chain_15_G_i1_r9 from rfl]; dsimp only [chain_15_G_i1_r9]
        exact MultiRankShapeCert.schurW (by omega) (408 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_fifteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_15_w4_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_15_G, caps_15_w4_1] using hRle) (by simpa [capsOf_15_G, caps_15_w4_1] using hcap_ne) s hs
      simpa [Whi_15_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_15_w15_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_15_G, caps_15_w15_2] using hRle) (by simpa [capsOf_15_G, caps_15_w15_2] using hcap_ne) s hs
      simpa [Whi_15_G] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_15_G_i0_r4_ok
      · exact chain_15_G_i0_r5_ok
      · exact chain_15_G_i0_r6_ok
      · exact chain_15_G_i0_r7_ok
      · exact chain_15_G_i0_r8_ok
      · exact chain_15_G_i0_r9_ok
    · interval_cases ck
      · exact chain_15_G_i1_r4_ok
      · exact chain_15_G_i1_r5_ok
      · exact chain_15_G_i1_r6_ok
      · exact chain_15_G_i1_r7_ok
      · exact chain_15_G_i1_r8_ok
      · exact chain_15_G_i1_r9_ok

end LonelyRunner.SixteenWCerts
