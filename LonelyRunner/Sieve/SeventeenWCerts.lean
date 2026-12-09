module

public import LonelyRunner.Sieve.FlagDispatch
public import LonelyRunner.Sieve.StagedCells
public import LonelyRunner.Sieve.SchurShapeWCertsLow16
public import LonelyRunner.Sieve.RelationCapsLow
public import LonelyRunner.Sieve.GenumCapsLow
public import LonelyRunner.Sieve.RelationRankSchur
public import LonelyRunner.Sieve.ProductBoundExt

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 17` (`n = 16`) Certificates

Generated deterministically by `scripts/emit_multirank_w_certs.py`.
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 2048,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 557.0000`
- **Track `P` (pure-kernel, zero `GenumCaps`):** `87` primes `[19..547]`, `ln(D · ∏ Q) = 472.1828 > B_tgt = 459.5000` across `9` `W`-intervals.
- **Track `G` (parameterized on `GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16`):** `85` primes `[19..509]`, `ln(D · ∏ Q) = 460.0251 > B_tgt = 456.5000` across `2` `W`-intervals.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.SeventeenWCerts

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

/-! ## §1  Base Parameters (`D = 12252240`, `M_16`) and Profile Row Caps -/

def facsBase16 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]

theorem checkDvdFacs_16_ok : PddWaste.checkDvdFacs 12252240 facsBase16 = true := by
  decide +kernel

private theorem checkDvdFacs_one_ok : PddWaste.checkDvdFacs 1 [] = true := by
  decide +kernel

private theorem baseLcm_16_dvd_ce (v : Fin 16 → ℕ) (hv : IsCounterexample v) :
    12252240 ∣ speedProd v := by
  rw [← baseLcm_sixteen]
  exact WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv

private theorem sharpM_16_bound_staged : ∀ x : ℝ, 0 < x → x ≤ 1 →
    x ^ 2 / (Staged.speedWeight x) ^ 16 ≤ (StagedCells.sharpM_16 : ℝ) := by
  intro x hx0 hx1
  simpa [Staged.speedWeight, WeightedRounding.speedWeight] using StagedCells.sharpM_16_bound x hx0 hx1

private theorem scCap16_P_rowCap_4 : ∀ a, 5 ≤ a → a ≤ 16 → scCap16 4 a ≤ 283 := by
  decide +kernel
private theorem scCap16_P_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 16 → scCap16 5 a ≤ 4240 := by
  decide +kernel
private theorem scCap16_P_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 16 → scCap16 6 a ≤ 73429 := by
  decide +kernel
private theorem scCap16_P_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 16 → scCap16 7 a ≤ 1101435 := by
  decide +kernel
private theorem scCap16_P_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 16 → scCap16 8 a ≤ 27163265 := by
  decide +kernel
private theorem scCap16_P_rowCap_9 : ∀ a, 10 ≤ a → a ≤ 16 → scCap16 9 a ≤ 38443359375 := by
  decide +kernel

/-- Unconditional `H₀ = 1320` `r = 0` shape inequality for any `n = 16` counterexample,
reusing the exact Bernstein brackets of `ProductBoundExtHigh.lean` (`ellipsoid_speed_product_bound_sixteen`). -/
theorem h0_shape_sixteen_1320 (v : Fin 16 → ℕ) (hv : IsCounterexample v)
    (k₀ : Fin 16) (hmax : ∀ k, v k ≤ v k₀) :
    let u : Fin 16 → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    let q : Fin 16 → ℝ := fun i => Staged.speedWeight (u i)
    ((1320 : ℚ) : ℝ) * (∏ i : Fin 16, u i) ^ ((2 : ℝ) / (16 : ℝ)) ≤
      (∑ i : Fin 16, u i ^ 2 / q i) * (∏ i : Fin 16, q i) := by
  refine h0_shape_of_ellipsoid_certs (n := 16) (K := 9) (p₁ := 127) (p₂ := 4) (pm := 1)
    (Cm := 220798552032138245004479671) (Cp := 3871327305132546708101277280948640813810843034618190713463998) (H₀ := 1320)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hv.1 hv.2 k₀ hmax
  · -- Middle factor: `A = 143`, `B = 16`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := 143) (B := 16) (r₁l := (26 / 383)) (r₁h := (11 / 162))
      (r₂l := (151 / 173)) (r₂h := (254 / 291)) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (26 / 383 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (26 / 383 : ℝ) ^ 2 := by norm_num
        suffices h : (26 / 383 : ℝ) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : (26 / 383 : ℝ) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((16 : ℝ) * ((26 / 383 : ℝ) - x) ^2 +
              (5652 / 383 : ℝ) * ((26 / 383 : ℝ) - x) * x +
              (212 / 146689 : ℝ) * x ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (16 : ℝ) * ((26 / 383 : ℝ) - x) ^2 +
              (5652 / 383 : ℝ) * ((26 / 383 : ℝ) - x) * x +
              (212 / 146689 : ℝ) * x ^2 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (11 / 162 : ℝ) := by linarith
        have hb : 0 ≤ (151 / 173 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((151 / 173 : ℝ) - (11 / 162 : ℝ)) ^ 2 := by norm_num
        suffices h : 0 ≤ ((151 / 173 : ℝ) - (11 / 162 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ((151 / 173 : ℝ) - (11 / 162 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            (1 / 486 : ℝ) * ((151 / 173 : ℝ) - x) ^2 +
              (2451469 / 14013 : ℝ) * ((151 / 173 : ℝ) - x) * (x - (11 / 162 : ℝ)) +
              (108 / 29929 : ℝ) * (x - (11 / 162 : ℝ)) ^2 := by ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (254 / 291 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (254 / 291 : ℝ)) ^ 2 := by norm_num
        suffices h : ((1 : ℝ) - (254 / 291 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (254 / 291 : ℝ)) ^ 2 *
            (-(2 * (143 : ℝ) - (16 : ℝ)) * x ^ 2 + 2 * ((143 : ℝ) - (16 : ℝ)) * x - (16 : ℝ)) =
            -((20 / 28227 : ℝ) * ((1 : ℝ) - x) ^2 +
              (8042 / 291 : ℝ) * ((1 : ℝ) - x) * (x - (254 / 291 : ℝ)) +
              (32 : ℝ) * (x - (254 / 291 : ℝ)) ^2) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (20 / 28227 : ℝ) * ((1 : ℝ) - x) ^2 +
              (8042 / 291 : ℝ) * ((1 : ℝ) - x) * (x - (254 / 291 : ℝ)) +
              (32 : ℝ) * (x - (254 / 291 : ℝ)) ^2 by positivity])
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = 144`, `Ap = 140`, `Bp = 28`, `Cp = 270`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := 16) (M := 144) (Ap := 140) (Bp := 28) (Cp := 270)
      (z₁l := (53 / 398)) (z₁h := (2 / 15)) (z₂l := (205 / 229)) (z₂h := (299 / 334))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ (53 / 398 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < (53 / 398 : ℝ) ^ 5 := by norm_num
        suffices h : (53 / 398 : ℝ) ^ 5 * pairDerivPoly 16 144 140 28 270 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : (53 / 398 : ℝ) ^ 5 * pairDerivPoly 16 144 140 28 270 x =
            -((114688 : ℝ) * ((53 / 398 : ℝ) - x) ^5 +
              (87331328 / 199 : ℝ) * ((53 / 398 : ℝ) - x) ^4 * x +
              (24903313968 / 39601 : ℝ) * ((53 / 398 : ℝ) - x) ^3 * x ^2 +
              (6303205181409 / 15761198 : ℝ) * ((53 / 398 : ℝ) - x) ^2 * x ^3 +
              (298700996525173 / 3136478402 : ℝ) * ((53 / 398 : ℝ) - x) * x ^4 +
              (20371232847755 / 2496636807992 : ℝ) * x ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (114688 : ℝ) * ((53 / 398 : ℝ) - x) ^5 +
              (87331328 / 199 : ℝ) * ((53 / 398 : ℝ) - x) ^4 * x +
              (24903313968 / 39601 : ℝ) * ((53 / 398 : ℝ) - x) ^3 * x ^2 +
              (6303205181409 / 15761198 : ℝ) * ((53 / 398 : ℝ) - x) ^2 * x ^3 +
              (298700996525173 / 3136478402 : ℝ) * ((53 / 398 : ℝ) - x) * x ^4 +
              (20371232847755 / 2496636807992 : ℝ) * x ^5 by positivity])
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (2 / 15 : ℝ) := by linarith
        have hb : 0 ≤ (205 / 229 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((205 / 229 : ℝ) - (2 / 15 : ℝ)) ^ 5 := by norm_num
        suffices h : 0 ≤ ((205 / 229 : ℝ) - (2 / 15 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ((205 / 229 : ℝ) - (2 / 15 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x =
            (5647264 / 50625 : ℝ) * ((205 / 229 : ℝ) - x) ^5 +
              (6317116959184 / 11593125 : ℝ) * ((205 / 229 : ℝ) - x) ^4 * (x - (2 / 15 : ℝ)) +
              (275144414525512 / 176988375 : ℝ) * ((205 / 229 : ℝ) - x) ^3 * (x - (2 / 15 : ℝ)) ^2 +
              (796995557528204 / 540404505 : ℝ) * ((205 / 229 : ℝ) - x) ^2 * (x - (2 / 15 : ℝ)) ^3 +
              (6395991370821552 / 13750292405 : ℝ) * ((205 / 229 : ℝ) - x) * (x - (2 / 15 : ℝ)) ^4 +
              (909984372728 / 629763392149 : ℝ) * (x - (2 / 15 : ℝ)) ^5 := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)
      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - (299 / 334 : ℝ) := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - (299 / 334 : ℝ)) ^ 5 := by norm_num
        suffices h : ((1 : ℝ) - (299 / 334 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - (299 / 334 : ℝ)) ^ 5 * pairDerivPoly 16 144 140 28 270 x =
            -((6793342510365 / 1039135884856 : ℝ) * ((1 : ℝ) - x) ^5 +
              (199156207943985 / 3111185284 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (299 / 334 : ℝ)) +
              (2452479752585 / 9314926 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (299 / 334 : ℝ)) ^2 +
              (11312809185 / 27889 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (299 / 334 : ℝ)) ^3 +
              (46332220 / 167 : ℝ) * ((1 : ℝ) - x) * (x - (299 / 334 : ℝ)) ^4 +
              (71080 : ℝ) * (x - (299 / 334 : ℝ)) ^5) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ (6793342510365 / 1039135884856 : ℝ) * ((1 : ℝ) - x) ^5 +
              (199156207943985 / 3111185284 : ℝ) * ((1 : ℝ) - x) ^4 * (x - (299 / 334 : ℝ)) +
              (2452479752585 / 9314926 : ℝ) * ((1 : ℝ) - x) ^3 * (x - (299 / 334 : ℝ)) ^2 +
              (11312809185 / 27889 : ℝ) * ((1 : ℝ) - x) ^2 * (x - (299 / 334 : ℝ)) ^3 +
              (46332220 / 167 : ℝ) * ((1 : ℝ) - x) * (x - (299 / 334 : ℝ)) ^4 +
              (71080 : ℝ) * (x - (299 / 334 : ℝ)) ^5 by positivity])
      (pair_hbox_of_nat 16 144 140 28 270
        3871327305132546708101277280948640813810843034618190713463998
        53 398 2 15 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide +kernel))
      (pair_hbox_of_nat 16 144 140 28 270
        3871327305132546708101277280948640813810843034618190713463998
        205 229 299 334 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide +kernel))
      (pair_hat1_of_nat (n := 16) (by omega) (by decide +kernel))

/-! ## §2  Unconditional Prime-Free Multi-Rank Log Bound (`< 557.0000`) -/

def B_pf_sixteen_W : ℚ := 557

def caps_16_w8_1_pairs : List (ℕ × ℕ) :=
  [(41, 4000), (41, 2000), (123, 4000), (41, 1000), (103, 2000), (63, 1000), (303, 4000), (179, 2000), (21, 200), (491, 4000), (23, 160), (677, 4000), (809, 4000), (31, 125), (0, 1)]
def caps_16_w8_1 : List ℚ := ratCapsToList caps_16_w8_1_pairs
theorem caps_16_w8_1_ok : checkRatCapsNatDyadic 16 2048 8 1 caps_16_w8_1_pairs = true := by
  decide +kernel

def chain_16_pf_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 1448960 / 2009,
  Dcell := 283,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000],
    B' := 28539 / 50,
    cert := { m := 1141, r := 14 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 3888000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 3 / 200, 9 / 400, 9 / 400, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102],
        ds := [2249 / 10000000, 3359 / 10000000, 4479 / 10000000, 5973 / 10000000, 1991 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000],
        B' := 55727 / 100,
        cert := { m := 1114, r := 27 / 50, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 1114, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1114, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 1114, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1114, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1114, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 1114, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1114, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1114, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 1114, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1114, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 718410000000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 17 / 1000, 9 / 400, 9 / 400, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102],
        ds := [249 / 1000000, 3321 / 10000000, 4429 / 10000000, 2953 / 5000000, 63 / 80000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000],
        B' := 27841 / 50,
        cert := { m := 1113, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1114, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1114, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 1114, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1114, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1114, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_pf_i0_r4_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 1 []
      B_pf_sixteen_W none caps_16_w8_1 chain_16_pf_i0_r4 = true := by
  decide +kernel

def chain_16_pf_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 819200 / 59,
  Dcell := 4240,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
    B' := 28121 / 50,
    cert := { m := 1124, r := 21 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1064400000000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 17 / 1000, 9 / 400, 9 / 400, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
        ds := [249 / 1000000, 3321 / 10000000, 4429 / 10000000, 2953 / 5000000, 63 / 80000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
        B' := 27423 / 50,
        cert := { m := 1096, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 1114, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1114, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 1114, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1114, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1114, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 1114, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1114, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1114, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 1114, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1114, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_pf_i0_r5_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 1 []
      B_pf_sixteen_W none caps_16_w8_1 chain_16_pf_i0_r5 = true := by
  decide +kernel

def chain_16_pf_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 375956480 / 1211,
  Dcell := 73429,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000],
    B' := 551,
    cert := { m := 1102, r := 0, t := 1 }
  },
  steps := []
}

theorem chain_16_pf_i0_r6_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 1 []
      B_pf_sixteen_W none caps_16_w8_1 chain_16_pf_i0_r6 = true := by
  decide +kernel

def chain_16_pf_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 2255738880 / 373,
  Dcell := 1101435,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000],
    B' := 53457 / 100,
    cert := { m := 1069, r := 7 / 50, t := 2 }
  },
  steps := []
}

theorem chain_16_pf_i0_r7_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 1 []
      B_pf_sixteen_W none caps_16_w8_1 chain_16_pf_i0_r7 = true := by
  decide +kernel

def chain_16_pf_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 278151833600 / 1427,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000],
    B' := 12962 / 25,
    cert := { m := 1036, r := 24 / 25, t := 6 }
  },
  steps := []
}

theorem chain_16_pf_i0_r8_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 1 []
      B_pf_sixteen_W none caps_16_w8_1 chain_16_pf_i0_r8 = true := by
  decide +kernel

def chain_16_pf_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 787320000000000 / 2171,
  Dcell := 38443359375,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000],
    B' := 53129 / 100,
    cert := { m := 1062, r := 29 / 50, t := 4 }
  },
  steps := []
}

theorem chain_16_pf_i0_r9_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 1 []
      B_pf_sixteen_W none caps_16_w8_1 chain_16_pf_i0_r9 = true := by
  decide +kernel

private def Wlo_16_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_16_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 8

private def capsOf_16_pf (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_16_w8_1

private def chainOf_16_pf (iv : Fin 1) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_16_pf_i0_r4
  | _, 1 => chain_16_pf_i0_r5
  | _, 2 => chain_16_pf_i0_r6
  | _, 3 => chain_16_pf_i0_r7
  | _, 4 => chain_16_pf_i0_r8
  | _, _ => chain_16_pf_i0_r9

private def ivList_16_pf : List (Fin 1) := List.finRange 1

/-- **Unconditional Prime-Free Multi-Rank `W`-Sliced Log Bound for `n = 16` (`k = 17`):**
Proves `Real.log (speedProd v : ℝ) < 557.0000` with ZERO `GenumCaps` and ZERO `hcell`/`hcoloop`. -/
theorem log_speedProd_lt_sixteen_multirank_W
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 16 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_pf_sixteen_W : ℝ) := by
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 16) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 1) (N_Q := 1) (Q := ∅) (facs := [])
    (tab := GcdShiftGen.dmaxTable 16) (Mn := StagedCells.sharpM_16)
    (B_mid := B_pf_sixteen_W) (B_prior := none)
    (by omega) (by intro q hq; simp at hq) (by simp)
    checkDvdFacs_one_ok (by simp) GcdShiftGen.checkDmaxTable_16_ok sharpM_16_bound_staged
    (fun _ h => by cases h)
    ivList_16_pf Wlo_16_pf Whi_16_pf capsOf_16_pf (fun _ => Fin 6) chainOf_16_pf
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_16_pf], by norm_num [Wlo_16_pf]; linarith, by norm_num [Whi_16_pf]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 16 := by
      have h := LonelyRunner.rieszDelta_sixteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 16) (r_hi := 9) (by omega) hδ
      scCap16 38443359375 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap16 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap16 r a ≤ (chainOf_16_pf iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap16 4 a ≤ 283 := scCap16_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap16 5 a ≤ 4240 := scCap16_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap16 6 a ≤ 73429 := scCap16_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap16 7 a ≤ 1101435 := scCap16_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap16 8 a ≤ 27163265 := scCap16_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap16 9 a ≤ 38443359375 := scCap16_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_16_pf iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 16) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_16_pf iv ⟨5, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_16_pf iv ⟨5, by omega⟩).Dcell = 38443359375 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_16_pf ⟨0, hiv⟩ ⟨0, hck⟩ = chain_16_pf_i0_r4 from rfl]; dsimp only [chain_16_pf_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2009 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_pf ⟨0, hiv⟩ ⟨1, hck⟩ = chain_16_pf_i0_r5 from rfl]; dsimp only [chain_16_pf_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (3127 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_pf ⟨0, hiv⟩ ⟨2, hck⟩ = chain_16_pf_i0_r6 from rfl]; dsimp only [chain_16_pf_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1211 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_pf ⟨0, hiv⟩ ⟨3, hck⟩ = chain_16_pf_i0_r7 from rfl]; dsimp only [chain_16_pf_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (373 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_pf ⟨0, hiv⟩ ⟨4, hck⟩ = chain_16_pf_i0_r8 from rfl]; dsimp only [chain_16_pf_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (1427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_pf ⟨0, hiv⟩ ⟨5, hck⟩ = chain_16_pf_i0_r9 from rfl]; dsimp only [chain_16_pf_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (2171 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w8_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_16_pf, caps_16_w8_1] using hRle) (by simpa [capsOf_16_pf, caps_16_w8_1] using hcap_ne) s hs
      simpa [Whi_16_pf] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_16_pf_i0_r4_ok
      · exact chain_16_pf_i0_r5_ok
      · exact chain_16_pf_i0_r6_ok
      · exact chain_16_pf_i0_r7_ok
      · exact chain_16_pf_i0_r8_ok
      · exact chain_16_pf_i0_r9_ok

/-! ## §3  Track `P` (Pure-Kernel, Zero `GenumCaps`, `87` primes, `B_tgt = 459.5000`) -/

def B_tgt_sixteen_W_P : ℚ := 919 / 2
def primes_sixteen_W_P : List ℕ := [
  19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 449, 457,
  487, 491, 509, 521, 523, 541, 547
]
def NQ_sixteen_W_P : ℕ := 950988815311238884915854179230664837278500171360039216768855637830554400264826463178017749791311262498365869645863977689847558091938886044837739903481717998841580156977011914962201551895344963680237
def modulus_sixteen_W_P : ℕ := 11651743202508973515321425208937120945897130939544326893264043800053031845100717385208236194703095502832978242709840462010657845156377297154002750355034844534126762062520024464976484342194221377801546980880

theorem primes_sixteen_W_P_primeCert_ok :
    StagedCells.checkPrimeCert 12252240 B_tgt_sixteen_W_P primes_sixteen_W_P
      460 0 0 1 modulus_sixteen_W_P = true := by
  decide +kernel

private theorem mod_sixteen_W_P_eq : 12252240 * NQ_sixteen_W_P = modulus_sixteen_W_P := by
  decide +kernel

def B_mid0_sixteen_W_P : ℚ := 529

def chain_16_P_m0_r0 : WIntervalChainRat := {
  r := 0,
  X := 128 / 165,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
    B' := 29293 / 50,
    cert := { m := 1171, r := 18 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 84082000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 17 / 1000, 9 / 400, 29 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 9 / 136, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [27 / 500000, 2349 / 10000000, 7439 / 10000000, 9919 / 10000000, 3347 / 2500000, 307 / 156250, 29643 / 10000000, 1581 / 400000, 527 / 100000, 53641 / 5000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 28729 / 50,
        cert := { m := 1149, r := 4 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1058, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1058, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1058, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1058, r := 0, t := 1 }),
        ((5, 10), .pdd (645000) { m := 1171, r := 0, t := 1 } 586 0 0 1),
        ((5, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((6, 9), .pdd (4280000) { m := 1171, r := 0, t := 1 } 586 0 0 1),
        ((6, 10), .pdd (1530000) { m := 1171, r := 0, t := 1 } 586 0 0 1),
        ((7, 8), .pdd (32500000) { m := 1171, r := 0, t := 1 } 586 0 0 1),
        ((7, 9), .pdd (8660000) { m := 1171, r := 0, t := 1 } 586 0 0 1),
        ((8, 7), .pdd (338000000) { m := 1171, r := 0, t := 1 } 586 0 0 1),
        ((8, 8), .pdd (57600000) { m := 1171, r := 0, t := 1 } 586 0 0 1)
      ]
    },
    {
      lamPrev := 20538000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 23 / 2000, 17 / 1000, 9 / 400, 17 / 500, 91 / 2000, 51 / 1000, 59 / 1000, 37 / 500, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [27 / 500000, 2361 / 5000000, 787 / 1250000, 8689 / 10000000, 3671 / 2000000, 12237 / 5000000, 32633 / 10000000, 43511 / 10000000, 959 / 156250, 16367 / 2000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 14163 / 25,
        cert := { m := 1133, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 13), .dmax { m := 1058, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1058, r := 0, t := 1 }),
        ((5, 9), .pdd (545000) { m := 1149, r := 0, t := 1 } 575 1 4 10),
        ((5, 10), .pdd (216000) { m := 1149, r := 0, t := 1 } 575 0 0 1),
        ((5, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((6, 8), .pdd (3553000) { m := 1149, r := 4 / 25, t := 2 } 575 16 262 10000),
        ((6, 9), .pdd (1080000) { m := 1149, r := 0, t := 1 } 575 0 0 1),
        ((6, 10), .pdd (427000) { m := 1149, r := 0, t := 1 } 575 0 0 1),
        ((7, 7), .pdd (44900000) { m := 1149, r := 0, t := 1 } 575 1 4 10),
        ((7, 8), .pdd (9100000) { m := 1149, r := 0, t := 1 } 575 0 0 1),
        ((7, 9), .pdd (2760000) { m := 1149, r := 0, t := 1 } 575 0 0 1),
        ((9, 6), .pdd (1490000000) { m := 1149, r := 4 / 25, t := 2 } 575 4 105 1000),
        ((9, 7), .pdd (158000000) { m := 1149, r := 0, t := 1 } 575 0 0 1)
      ]
    },
    {
      lamPrev := 7495100000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 17 / 1000, 51 / 2000, 73 / 2000, 93 / 2000, 59 / 1000, 61 / 1000, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [27 / 500000, 2361 / 5000000, 787 / 1250000, 3477 / 2500000, 1159 / 625000, 12363 / 5000000, 32969 / 10000000, 43959 / 10000000, 58613 / 10000000, 78151 / 10000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 14079 / 25,
        cert := { m := 1126, r := 8 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 1058, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1058, r := 0, t := 1 }),
        ((4, 10), .pdd (51400) { m := 1133, r := 0, t := 1 } 567 1 48 100),
        ((4, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1058, r := 0, t := 1 }),
        ((5, 9), .pdd (250000) { m := 1133, r := 0, t := 1 } 567 0 0 1),
        ((5, 10), .pdd (107000) { m := 1133, r := 0, t := 1 } 567 0 0 1),
        ((5, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((6, 8), .pdd (1610000) { m := 1133, r := 0, t := 1 } 567 0 0 1),
        ((6, 9), .pdd (535000) { m := 1133, r := 0, t := 1 } 567 0 0 1),
        ((6, 10), .pdd (228000) { m := 1133, r := 0, t := 1 } 567 0 0 1),
        ((7, 7), .pdd (13100000) { m := 1133, r := 0, t := 1 } 567 0 0 1),
        ((7, 8), .pdd (3010000) { m := 1133, r := 0, t := 1 } 567 0 0 1),
        ((7, 9), .pdd (1000000) { m := 1133, r := 0, t := 1 } 567 0 0 1),
        ((8, 6), .pdd (299000000) { m := 1133, r := 0, t := 1 } 567 2 24 100),
        ((8, 7), .pdd (37900000) { m := 1133, r := 0, t := 1 } 567 0 0 1),
        ((8, 8), .pdd (8700000) { m := 1133, r := 0, t := 1 } 567 0 0 1),
        ((9, 6), .pdd (479000000) { m := 1133, r := 0, t := 1 } 567 0 0 1),
        ((9, 7), .pdd (60700000) { m := 1133, r := 0, t := 1 } 567 0 0 1)
      ]
    },
    {
      lamPrev := 4928300000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 1 / 80, 17 / 1000, 7 / 250, 73 / 2000, 93 / 2000, 59 / 1000, 133 / 2000, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [639 / 10000000, 4679 / 10000000, 6239 / 10000000, 3477 / 2500000, 1159 / 625000, 12363 / 5000000, 32969 / 10000000, 43959 / 10000000, 58613 / 10000000, 78151 / 10000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 14049 / 25,
        cert := { m := 1123, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .dmax { m := 1058, r := 0, t := 1 }),
        ((4, 10), .pdd (35400) { m := 1126, r := 0, t := 1 } 564 4 2 10),
        ((4, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1058, r := 0, t := 1 }),
        ((8, 6), .pdd (152000000) { m := 1126, r := 3 / 10, t := 2 } 564 8 105 1000),
        ((8, 7), .pdd (20700000) { m := 1126, r := 0, t := 1 } 564 0 0 1),
        ((8, 8), .pdd (5000000) { m := 1126, r := 0, t := 1 } 564 0 0 1)
      ]
    },
    {
      lamPrev := 4241400000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 1 / 80, 17 / 1000, 29 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 137 / 2000, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [809 / 10000000, 2303 / 5000000, 3071 / 5000000, 3477 / 2500000, 1159 / 625000, 12363 / 5000000, 32969 / 10000000, 43959 / 10000000, 58613 / 10000000, 78151 / 10000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 56033 / 100,
        cert := { m := 1120, r := 33 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1058, r := 0, t := 1 }),
        ((4, 10), .pdd (30900) { m := 1123, r := 9 / 10, t := 2 } 562 0 0 1),
        ((4, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1058, r := 0, t := 1 }),
        ((8, 6), .pdd (119000000) { m := 1123, r := 9 / 10, t := 4 } 562 1 4 100),
        ((8, 7), .pdd (16700000) { m := 1123, r := 0, t := 1 } 562 0 0 1),
        ((8, 8), .pdd (4120000) { m := 1123, r := 0, t := 1 } 562 0 0 1)
      ]
    },
    {
      lamPrev := 3457000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 1 / 80, 17 / 1000, 29 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 143 / 2000, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [999 / 10000000, 1131 / 2500000, 6033 / 10000000, 3477 / 2500000, 1159 / 625000, 12363 / 5000000, 32969 / 10000000, 43959 / 10000000, 58613 / 10000000, 78151 / 10000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 55893 / 100,
        cert := { m := 1117, r := 43 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1058, r := 0, t := 1 }),
        ((8, 6), .pdd (85750000) { m := 1120, r := 33 / 50, t := 4 } 561 32 209 10000),
        ((8, 7), .pdd (12400000) { m := 1120, r := 0, t := 1 } 561 0 0 1),
        ((8, 8), .pdd (3140000) { m := 1120, r := 0, t := 1 } 561 0 0 1)
      ]
    },
    {
      lamPrev := 2901800000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 1 / 80, 9 / 500, 29 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 37 / 500, 19 / 250, 87 / 1000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 2517 / 5000000, 6713 / 10000000, 7439 / 5000000, 9919 / 5000000, 26451 / 10000000, 8817 / 2500000, 1881 / 400000, 62701 / 10000000, 41801 / 5000000, 162429 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 27643 / 50,
        cert := { m := 1105, r := 18 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1058, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1058, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1058, r := 0, t := 1 }),
        ((8, 6), .pdd (64900000) { m := 1117, r := 43 / 50, t := 4 } 559 1 7 100),
        ((8, 7), .pdd (9690000) { m := 1117, r := 0, t := 1 } 559 0 0 1),
        ((8, 8), .pdd (2500000) { m := 1117, r := 0, t := 1 } 559 0 0 1),
        ((10, 5), .pdd (5890000000) { m := 1117, r := 4 / 5, t := 2 } 559 1 7 100),
        ((10, 6), .pdd (337000000) { m := 1117, r := 0, t := 1 } 559 0 0 1)
      ]
    },
    {
      lamPrev := 1358900000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 1 / 80, 43 / 2000, 29 / 1000, 17 / 400, 107 / 2000, 59 / 1000, 19 / 250, 19 / 250, 199 / 2000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 5039 / 10000000, 577 / 500000, 15387 / 10000000, 20517 / 10000000, 27357 / 10000000, 36477 / 10000000, 12159 / 2500000, 4053 / 625000, 50173 / 5000000, 26759 / 2000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 54699 / 100,
        cert := { m := 1093, r := 49 / 50, t := 6 }
      },
      closures := [
        ((3, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1058, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1058, r := 0, t := 1 }),
        ((5, 8), .pdd (162000) { m := 1105, r := 7 / 10, t := 2 } 553 1 1 10),
        ((5, 9), .pdd (63200) { m := 1105, r := 0, t := 1 } 553 0 0 1),
        ((5, 10), .pdd (30500) { m := 1105, r := 0, t := 1 } 553 0 0 1),
        ((5, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((6, 7), .pdd (1190000) { m := 1105, r := 7 / 10, t := 2 } 553 1 1 10),
        ((6, 8), .pdd (337000) { m := 1105, r := 0, t := 1 } 553 0 0 1),
        ((6, 9), .pdd (131000) { m := 1105, r := 0, t := 1 } 553 0 0 1),
        ((6, 10), .pdd (63300) { m := 1105, r := 0, t := 1 } 553 0 0 1),
        ((8, 6), .pdd (27400000) { m := 1105, r := 0, t := 1 } 553 0 0 1),
        ((8, 7), .pdd (4660000) { m := 1105, r := 0, t := 1 } 553 0 0 1),
        ((8, 8), .pdd (1320000) { m := 1105, r := 0, t := 1 } 553 0 0 1),
        ((10, 5), .pdd (1370000000) { m := 1105, r := 0, t := 1 } 553 0 0 1),
        ((10, 6), .pdd (95600000) { m := 1105, r := 0, t := 1 } 553 0 0 1)
      ]
    },
    {
      lamPrev := 652600000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 3 / 200, 9 / 400, 33 / 1000, 93 / 2000, 59 / 1000, 67 / 1000, 19 / 250, 87 / 1000, 199 / 2000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 7789 / 10000000, 703 / 625000, 16497 / 10000000, 21997 / 10000000, 2933 / 1000000, 39107 / 10000000, 52143 / 10000000, 2781 / 400000, 927 / 100000, 123601 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 13541 / 25,
        cert := { m := 1083, r := 7 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 1058, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1058, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1058, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1058, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1058, r := 0, t := 1 }),
        ((4, 9), .pdd (17200) { m := 1093, r := 9 / 10, t := 4 } 547 0 0 1),
        ((4, 10), .pdd (8740) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((4, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1058, r := 0, t := 1 }),
        ((5, 8), .pdd (80200) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((5, 9), .pdd (33500) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((5, 10), .pdd (17000) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((5, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((6, 7), .pdd (511000) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((6, 8), .pdd (159000) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((6, 9), .pdd (66400) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((6, 10), .pdd (33800) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((7, 6), .pdd (5980000) { m := 1093, r := 9 / 10, t := 4 } 547 0 0 1),
        ((7, 7), .pdd (1160000) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((7, 8), .pdd (360000) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((7, 9), .pdd (150000) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((9, 5), .pdd (293400000) { m := 1093, r := 49 / 50, t := 6 } 547 1 1 100),
        ((9, 6), .pdd (24700000) { m := 1093, r := 0, t := 1 } 547 0 0 1),
        ((9, 7), .pdd (4780000) { m := 1093, r := 0, t := 1 } 547 0 0 1)
      ]
    },
    {
      lamPrev := 334210000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 17 / 1000, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 19 / 250, 199 / 2000, 199 / 2000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [2559 / 10000000, 379 / 500000, 10107 / 10000000, 16497 / 10000000, 21997 / 10000000, 2933 / 1000000, 39107 / 10000000, 52143 / 10000000, 2781 / 400000, 927 / 100000, 123601 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 53671 / 100,
        cert := { m := 1073, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1058, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1058, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 1058, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1058, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1058, r := 0, t := 1 }),
        ((4, 9), .pdd (9670) { m := 1083, r := 0, t := 1 } 542 0 0 1),
        ((4, 10), .pdd (5160) { m := 1083, r := 0, t := 1 } 542 0 0 1),
        ((4, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1058, r := 0, t := 1 }),
        ((7, 6), .pdd (2210000) { m := 1083, r := 0, t := 1 } 542 0 0 1),
        ((7, 7), .pdd (480000) { m := 1083, r := 0, t := 1 } 542 0 0 1),
        ((7, 8), .pdd (162000) { m := 1083, r := 0, t := 1 } 542 0 0 1),
        ((7, 9), .pdd (72100) { m := 1083, r := 0, t := 1 } 542 0 0 1),
        ((9, 5), .pdd (80600000) { m := 1083, r := 0, t := 1 } 542 1 3 10),
        ((9, 6), .pdd (8080000) { m := 1083, r := 0, t := 1 } 542 0 0 1),
        ((9, 7), .pdd (1760000) { m := 1083, r := 0, t := 1 } 542 0 0 1)
      ]
    },
    {
      lamPrev := 180570000000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 17 / 1000, 9 / 400, 73 / 2000, 6 / 125, 59 / 1000, 303 / 4000, 33 / 400, 199 / 2000, 199 / 2000, 14 / 125, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [2889 / 10000000, 7439 / 10000000, 9919 / 10000000, 17853 / 10000000, 4761 / 2000000, 1587 / 500000, 529 / 125000, 56427 / 10000000, 75237 / 10000000, 100317 / 10000000, 33439 / 2500000, 147721 / 5000000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 13298 / 25,
        cert := { m := 1063, r := 21 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 1058, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1058, r := 0, t := 1 }),
        ((5, 7), .pdd (80200) { m := 1073, r := 2 / 5, t := 2 } 537 1 29 100),
        ((5, 8), .pdd (29200) { m := 1073, r := 0, t := 1 } 537 0 0 1),
        ((5, 9), .pdd (13800) { m := 1073, r := 0, t := 1 } 537 0 0 1),
        ((5, 10), .pdd (7670) { m := 1073, r := 0, t := 1 } 537 0 0 1),
        ((5, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((8, 5), .pdd (22600000) { m := 1073, r := 2 / 5, t := 2 } 537 2 14 100),
        ((8, 6), .pdd (2660000) { m := 1073, r := 0, t := 1 } 537 0 0 1),
        ((8, 7), .pdd (644000) { m := 1073, r := 0, t := 1 } 537 0 0 1),
        ((8, 8), .pdd (235000) { m := 1073, r := 0, t := 1 } 537 0 0 1),
        ((11, 4), .pdd (6380000000) { m := 1073, r := 2 / 5, t := 2 } 537 2 145 1000),
        ((11, 5), .pdd (177000000) { m := 1073, r := 0, t := 1 } 537 0 0 1)
      ]
    },
    {
      lamPrev := 99211000000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 17 / 1000, 53 / 2000, 39 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 199 / 2000, 199 / 2000, 259 / 2000, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [2889 / 10000000, 8669 / 10000000, 14253 / 10000000, 3801 / 2000000, 25341 / 10000000, 33789 / 10000000, 45053 / 10000000, 60071 / 10000000, 16019 / 2000000, 53397 / 5000000, 85967 / 5000000, 114623 / 5000000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 52431 / 100,
        cert := { m := 1048, r := 31 / 50, t := 6 }
      },
      closures := [
        ((3, 10), .pdd (1090) { m := 1063, r := 4 / 5, t := 4 } 532 1 8 100),
        ((3, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1058, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1058, r := 0, t := 1 }),
        ((4, 8), .pdd (8040) { m := 1063, r := 4 / 5, t := 4 } 532 1 8 100),
        ((4, 9), .pdd (4000) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((4, 10), .pdd (2330) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((4, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1058, r := 0, t := 1 }),
        ((5, 7), .pdd (42200) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((5, 8), .pdd (16600) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((5, 9), .pdd (8240) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((5, 10), .pdd (4800) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((5, 11), .dmax { m := 1058, r := 0, t := 1 }),
        ((6, 6), .pdd (324000) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((6, 7), .pdd (87000) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((6, 8), .pdd (34200) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((6, 9), .pdd (17000) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((6, 10), .pdd (9900) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((8, 5), .pdd (8270000) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((8, 6), .pdd (1140000) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((8, 7), .pdd (305000) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((8, 8), .pdd (120000) { m := 1063, r := 0, t := 1 } 532 0 0 1),
        ((11, 4), .pdd (1290000000) { m := 1063, r := 4 / 5, t := 4 } 532 1 8 100),
        ((11, 5), .pdd (46400000) { m := 1063, r := 0, t := 1 } 532 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_m0_r0_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_mid0_sixteen_W_P none caps_16_w8_1 chain_16_P_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_sixteen_W_P_m0
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_sixteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 16 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_sixteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_sixteen_W_P primes_sixteen_W_P
    460 0 0 1 modulus_sixteen_W_P primes_sixteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_sixteen_W_P.toFinset, q) = NQ_sixteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_sixteen_W_P_eq.symm)
  have hdvd : 12252240 * NQ_sixteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_16_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 16) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_sixteen_W_P) (Q := primes_sixteen_W_P.toFinset) (facs := facsBase16)
    (tab := GcdShiftGen.dmaxTable 16) (Mn := StagedCells.sharpM_16)
    (B_mid := B_mid0_sixteen_W_P) (H0 := 1320) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_16_ok hdvd GcdShiftGen.checkDmaxTable_16_ok sharpM_16_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_16_w8_1 chain_16_P_m0_r0
    rfl (by norm_num [chain_16_P_m0_r0]) rfl (by norm_num [chain_16_P_m0_r0])
    (fun k₀ hmax => h0_shape_sixteen_1320 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_16_P_m0_r0, caps_16_w8_1] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w8_1_ok j hj1 hjle R hR0
        (by simpa [caps_16_w8_1] using hRle) (by simpa [caps_16_w8_1] using hcap_ne) s hs)
    chain_16_P_m0_r0_ok

def B_mid1_sixteen_W_P : ℚ := 525

def chain_16_P_m1_r0 : WIntervalChainRat := {
  r := 0,
  X := 128 / 165,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
    B' := 29293 / 50,
    cert := { m := 1171, r := 18 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 84082000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 17 / 1000, 9 / 400, 3 / 100, 41 / 1000, 19 / 400, 59 / 1000, 71 / 1000, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [27 / 500000, 2349 / 10000000, 7439 / 10000000, 9919 / 10000000, 3937 / 2500000, 23247 / 10000000, 7749 / 2500000, 187 / 40000, 31167 / 5000000, 10389 / 1250000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 28547 / 50,
        cert := { m := 1141, r := 22 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1050, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1050, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1050, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1050, r := 0, t := 1 }),
        ((5, 9), .pdd (1840) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 10), .pdd (1370) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((6, 8), .pdd (5340) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((6, 9), .pdd (3630) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((6, 10), .pdd (2710) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 7), .pdd (22300) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 8), .pdd (13100) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 9), .pdd (8880) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((8, 7), .pdd (41600) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((8, 8), .pdd (24400) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((9, 6), .pdd (164000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((9, 7), .pdd (75300) { m := 1058, r := 0, t := 1 } 529 0 0 1)
      ]
    },
    {
      lamPrev := 13022000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 11 / 1000, 17 / 1000, 51 / 2000, 73 / 2000, 93 / 2000, 59 / 1000, 13 / 200, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [27 / 500000, 2149 / 5000000, 6719 / 10000000, 3477 / 2500000, 1159 / 625000, 12363 / 5000000, 32969 / 10000000, 43959 / 10000000, 58613 / 10000000, 78151 / 10000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 2817 / 5,
        cert := { m := 1126, r := 4 / 5, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 1050, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1050, r := 0, t := 1 }),
        ((4, 10), .pdd (789) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((4, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1050, r := 0, t := 1 }),
        ((5, 9), .pdd (2330) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 10), .pdd (1640) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((6, 8), .pdd (7880) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((6, 9), .pdd (4970) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((6, 10), .pdd (3500) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 7), .pdd (27700) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 8), .pdd (14800) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 9), .pdd (9330) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((8, 6), .pdd (165000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((8, 7), .pdd (66900) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((8, 8), .pdd (35700) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((9, 6), .pdd (316000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((9, 7), .pdd (128000) { m := 1058, r := 0, t := 1 } 529 0 0 1)
      ]
    },
    {
      lamPrev := 5073600000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 17 / 1000, 29 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 19 / 250, 19 / 250, 37 / 400, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [27 / 500000, 2361 / 5000000, 787 / 1250000, 15837 / 10000000, 21117 / 10000000, 7039 / 2500000, 18771 / 5000000, 50057 / 10000000, 66743 / 10000000, 50173 / 5000000, 26759 / 2000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 27871 / 50,
        cert := { m := 1114, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 13), .dmax { m := 1050, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1050, r := 0, t := 1 }),
        ((4, 10), .pdd (858) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((4, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1050, r := 0, t := 1 }),
        ((8, 6), .pdd (165000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((8, 7), .pdd (63000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((8, 8), .pdd (32100) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((10, 5), .pdd (3310000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((10, 6), .pdd (747000) { m := 1058, r := 0, t := 1 } 529 0 0 1)
      ]
    },
    {
      lamPrev := 2404300000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 1 / 80, 17 / 1000, 29 / 1000, 83 / 2000, 53 / 1000, 59 / 1000, 19 / 250, 19 / 250, 199 / 2000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [809 / 10000000, 2303 / 5000000, 3071 / 5000000, 15837 / 10000000, 21117 / 10000000, 7039 / 2500000, 18771 / 5000000, 50057 / 10000000, 66743 / 10000000, 50173 / 5000000, 26759 / 2000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 55459 / 100,
        cert := { m := 1109, r := 9 / 50, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 1050, r := 0, t := 1 }),
        ((5, 8), .pdd (5320) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 9), .pdd (3140) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 10), .pdd (2100) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((6, 7), .pdd (22030) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((6, 8), .pdd (10800) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((6, 9), .pdd (6390) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((6, 10), .pdd (4270) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((10, 5), .pdd (3890000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((10, 6), .pdd (820000) { m := 1058, r := 0, t := 1 } 529 0 0 1)
      ]
    },
    {
      lamPrev := 1686500000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 1 / 80, 9 / 500, 29 / 1000, 89 / 2000, 113 / 2000, 61 / 1000, 19 / 250, 81 / 1000, 199 / 2000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 2517 / 5000000, 6713 / 10000000, 131 / 78125, 11179 / 5000000, 29811 / 10000000, 9937 / 2500000, 26499 / 5000000, 14133 / 2000000, 4711 / 500000, 125627 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 27411 / 50,
        cert := { m := 1096, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1050, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1050, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1050, r := 0, t := 1 }),
        ((5, 8), .pdd (5330) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 9), .pdd (3110) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 10), .pdd (2050) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((6, 7), .pdd (22200) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((6, 8), .pdd (10700) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((6, 9), .pdd (6240) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((6, 10), .pdd (4120) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 6), .pdd (163000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 7), .pdd (57800) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 8), .pdd (27800) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 9), .pdd (16200) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((9, 5), .pdd (3300000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((9, 6), .pdd (671000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((9, 7), .pdd (238000) { m := 1058, r := 0, t := 1 } 529 0 0 1)
      ]
    },
    {
      lamPrev := 760710000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 1 / 80, 11 / 500, 17 / 500, 93 / 2000, 59 / 1000, 71 / 1000, 19 / 250, 187 / 2000, 199 / 2000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 5039 / 10000000, 12417 / 10000000, 4139 / 2500000, 883 / 400000, 14717 / 5000000, 19623 / 5000000, 52329 / 10000000, 17443 / 2500000, 9303 / 1000000, 124041 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 5441 / 10,
        cert := { m := 1088, r := 1 / 5, t := 4 }
      },
      closures := [
        ((3, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1050, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1050, r := 0, t := 1 }),
        ((4, 9), .pdd (1810) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((4, 10), .pdd (1170) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((4, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1050, r := 0, t := 1 }),
        ((5, 8), .pdd (6520) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 9), .pdd (3690) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 10), .pdd (2380) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((6, 7), .pdd (27900) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((6, 8), .pdd (12900) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((6, 9), .pdd (7300) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((6, 10), .pdd (4700) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 6), .pdd (163000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 7), .pdd (54800) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 8), .pdd (25400) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 9), .pdd (14300) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((9, 5), .pdd (3280000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((9, 6), .pdd (620000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((9, 7), .pdd (208000) { m := 1058, r := 0, t := 1 } 529 0 0 1)
      ]
    },
    {
      lamPrev := 454860000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 29 / 2000, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 19 / 250, 199 / 2000, 199 / 2000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 7199 / 10000000, 5919 / 5000000, 16497 / 10000000, 21997 / 10000000, 2933 / 1000000, 39107 / 10000000, 52143 / 10000000, 2781 / 400000, 927 / 100000, 123601 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 27093 / 50,
        cert := { m := 1083, r := 18 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 1050, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1050, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1050, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1050, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1050, r := 0, t := 1 }),
        ((4, 9), .pdd (1930) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((4, 10), .pdd (1220) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((4, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1050, r := 0, t := 1 }),
        ((7, 6), .pdd (177000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 7), .pdd (57400) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 8), .pdd (25900) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((7, 9), .pdd (14400) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((9, 5), .pdd (3590000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((9, 6), .pdd (647000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((9, 7), .pdd (210000) { m := 1058, r := 0, t := 1 } 529 0 0 1)
      ]
    },
    {
      lamPrev := 343580000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 19 / 250, 199 / 2000, 199 / 2000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1439 / 10000000, 403 / 500000, 10747 / 10000000, 16497 / 10000000, 21997 / 10000000, 2933 / 1000000, 39107 / 10000000, 52143 / 10000000, 2781 / 400000, 927 / 100000, 123601 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 54033 / 100,
        cert := { m := 1080, r := 33 / 50, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 1050, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1050, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 1050, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1050, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1050, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 284000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 17 / 1000, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 79 / 1000, 199 / 2000, 199 / 2000, 219 / 2000, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1689 / 10000000, 7953 / 10000000, 2651 / 2500000, 2129 / 1250000, 2271 / 1000000, 757 / 250000, 20187 / 5000000, 6729 / 1250000, 2243 / 312500, 47851 / 5000000, 127603 / 10000000, 31759 / 1000000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 26879 / 50,
        cert := { m := 1075, r := 4 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1050, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1050, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 1050, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1050, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1050, r := 0, t := 1 }),
        ((8, 5), .pdd (3300000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((8, 6), .pdd (570000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((8, 7), .pdd (179000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((8, 8), .pdd (78900) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((11, 4), .pdd (486000000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((11, 5), .pdd (24900000) { m := 1058, r := 0, t := 1 } 529 0 0 1)
      ]
    },
    {
      lamPrev := 201310000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 17 / 1000, 9 / 400, 73 / 2000, 97 / 2000, 59 / 1000, 303 / 4000, 169 / 2000, 199 / 2000, 199 / 2000, 233 / 2000, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [2559 / 10000000, 379 / 500000, 10107 / 10000000, 4823 / 2500000, 25723 / 10000000, 17149 / 5000000, 45731 / 10000000, 2439 / 400000, 813 / 100000, 271 / 25000, 29373 / 2000000, 63579 / 2500000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 5287 / 10,
        cert := { m := 1057, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1050, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1050, r := 0, t := 1 }),
        ((5, 7), .pdd (22300) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 8), .pdd (9640) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 9), .pdd (5180) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 10), .pdd (3200) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((5, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((8, 5), .pdd (3320000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((8, 6), .pdd (554000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((8, 7), .pdd (170000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((8, 8), .pdd (73700) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((11, 4), .pdd (487000000) { m := 1058, r := 0, t := 1 } 529 0 0 1),
        ((11, 5), .pdd (23800000) { m := 1058, r := 0, t := 1 } 529 0 0 1)
      ]
    },
    {
      lamPrev := 66343000000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 17 / 1000, 29 / 1000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 199 / 2000, 221 / 2000, 27 / 200, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [2889 / 10000000, 8669 / 10000000, 1 / 640, 10417 / 5000000, 27779 / 10000000, 37039 / 10000000, 24693 / 5000000, 65849 / 10000000, 87799 / 10000000, 58533 / 5000000, 19511 / 1250000, 104059 / 5000000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 25999 / 50,
        cert := { m := 1039, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 1050, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1050, r := 0, t := 1 }),
        ((3, 10), .pdd (786) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((3, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1050, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1050, r := 0, t := 1 }),
        ((4, 8), .pdd (5560) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((4, 9), .pdd (2870) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((4, 10), .pdd (1720) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((4, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1050, r := 0, t := 1 }),
        ((5, 7), .pdd (29800) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((5, 8), .pdd (12300) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((5, 9), .pdd (6340) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((5, 10), .pdd (3800) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((5, 11), .dmax { m := 1050, r := 0, t := 1 }),
        ((6, 6), .pdd (213000) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((6, 7), .pdd (61400) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((6, 8), .pdd (25300) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((6, 9), .pdd (13100) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((6, 10), .pdd (7850) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((8, 5), .pdd (4900000) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((8, 6), .pdd (748000) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((8, 7), .pdd (215000) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((8, 8), .pdd (88800) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((10, 4), .pdd (439000000) { m := 1057, r := 2 / 5, t := 4 } 529 16 187 10000),
        ((10, 5), .pdd (18800000) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((10, 6), .pdd (2860000) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((11, 4), .pdd (548000000) { m := 1057, r := 0, t := 1 } 529 0 0 1),
        ((11, 5), .pdd (23400000) { m := 1057, r := 0, t := 1 } 529 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_m1_r0_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_mid1_sixteen_W_P (some B_mid0_sixteen_W_P) caps_16_w8_1 chain_16_P_m1_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_sixteen_W_P_m1
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_sixteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 16 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_sixteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_sixteen_W_P primes_sixteen_W_P
    460 0 0 1 modulus_sixteen_W_P primes_sixteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_sixteen_W_P.toFinset, q) = NQ_sixteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_sixteen_W_P_eq.symm)
  have hdvd : 12252240 * NQ_sixteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_16_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 16) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_sixteen_W_P) (Q := primes_sixteen_W_P.toFinset) (facs := facsBase16)
    (tab := GcdShiftGen.dmaxTable 16) (Mn := StagedCells.sharpM_16)
    (B_mid := B_mid1_sixteen_W_P) (H0 := 1320) (B_prior := (some B_mid0_sixteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_16_ok hdvd GcdShiftGen.checkDmaxTable_16_ok sharpM_16_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_sixteen_W_P_m0 hprev hprime_divs v hv hprim) (by norm_num)
    caps_16_w8_1 chain_16_P_m1_r0
    rfl (by norm_num [chain_16_P_m1_r0]) rfl (by norm_num [chain_16_P_m1_r0])
    (fun k₀ hmax => h0_shape_sixteen_1320 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_16_P_m1_r0, caps_16_w8_1] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w8_1_ok j hj1 hjle R hR0
        (by simpa [caps_16_w8_1] using hRle) (by simpa [caps_16_w8_1] using hcap_ne) s hs)
    chain_16_P_m1_r0_ok

def B_mid2_sixteen_W_P : ℚ := 523

def chain_16_P_m2_r0 : WIntervalChainRat := {
  r := 0,
  X := 128 / 165,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
    B' := 29293 / 50,
    cert := { m := 1171, r := 18 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 84082000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 17 / 1000, 9 / 400, 61 / 2000, 83 / 2000, 6 / 125, 59 / 1000, 9 / 125, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [27 / 500000, 2349 / 10000000, 7439 / 10000000, 9919 / 10000000, 8479 / 5000000, 23547 / 10000000, 7849 / 2500000, 9257 / 2000000, 30857 / 5000000, 41143 / 5000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 28519 / 50,
        cert := { m := 1140, r := 19 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1046, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1046, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((5, 9), .pdd (1100) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 10), .pdd (867) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((6, 8), .pdd (3010) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 9), .pdd (2190) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 10), .pdd (1720) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 7), .pdd (11600) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 8), .pdd (7380) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 9), .pdd (5350) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 7), .pdd (22100) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 8), .pdd (14100) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 6), .pdd (73900) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 7), .pdd (38300) { m := 1050, r := 0, t := 1 } 525 0 0 1)
      ]
    },
    {
      lamPrev := 12145000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 21 / 2000, 17 / 1000, 13 / 500, 73 / 2000, 93 / 2000, 59 / 1000, 67 / 1000, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [27 / 500000, 967 / 2500000, 7149 / 10000000, 3477 / 2500000, 1159 / 625000, 12363 / 5000000, 32969 / 10000000, 43959 / 10000000, 58613 / 10000000, 78151 / 10000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 28187 / 50,
        cert := { m := 1127, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 1046, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1046, r := 0, t := 1 }),
        ((4, 10), .pdd (510) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((4, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((5, 9), .pdd (1470) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 10), .pdd (1090) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((6, 8), .pdd (4670) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 9), .pdd (3140) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 10), .pdd (2330) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 7), .pdd (15100) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 8), .pdd (8770) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 9), .pdd (5890) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 6), .pdd (73800) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 7), .pdd (33600) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 8), .pdd (19500) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 6), .pdd (154000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 7), .pdd (70000) { m := 1050, r := 0, t := 1 } 525 0 0 1)
      ]
    },
    {
      lamPrev := 5298500000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 17 / 1000, 29 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 19 / 250, 19 / 250, 47 / 500, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [27 / 500000, 2361 / 5000000, 787 / 1250000, 15837 / 10000000, 21117 / 10000000, 7039 / 2500000, 18771 / 5000000, 50057 / 10000000, 66743 / 10000000, 50173 / 5000000, 26759 / 2000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 27871 / 50,
        cert := { m := 1114, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 13), .dmax { m := 1046, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1046, r := 0, t := 1 }),
        ((4, 10), .pdd (552) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((4, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((8, 6), .pdd (76300) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 7), .pdd (32900) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 8), .pdd (18300) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((10, 5), .pdd (1203000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((10, 6), .pdd (326000) { m := 1050, r := 0, t := 1 } 525 0 0 1)
      ]
    },
    {
      lamPrev := 2404300000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 1 / 80, 17 / 1000, 29 / 1000, 21 / 500, 107 / 2000, 59 / 1000, 19 / 250, 31 / 400, 199 / 2000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [639 / 10000000, 4679 / 10000000, 6239 / 10000000, 8251 / 5000000, 22003 / 10000000, 14669 / 5000000, 19559 / 5000000, 26079 / 5000000, 8693 / 1250000, 96399 / 10000000, 128533 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 55489 / 100,
        cert := { m := 1109, r := 39 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1046, r := 0, t := 1 }),
        ((5, 8), .pdd (3020) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 9), .pdd (1900) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 10), .pdd (1340) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((6, 7), .pdd (11500) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 8), .pdd (6140) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 9), .pdd (3870) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 10), .pdd (2730) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 5), .pdd (1230000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 6), .pdd (308000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 7), .pdd (126000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((10, 5), .pdd (1540000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((10, 6), .pdd (386000) { m := 1050, r := 0, t := 1 } 525 0 0 1)
      ]
    },
    {
      lamPrev := 1751900000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 1 / 80, 7 / 400, 29 / 1000, 9 / 200, 57 / 1000, 123 / 2000, 19 / 250, 33 / 400, 199 / 2000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [999 / 10000000, 241 / 500000, 6427 / 10000000, 8397 / 5000000, 22393 / 10000000, 14929 / 5000000, 39811 / 10000000, 26541 / 5000000, 8847 / 1250000, 2949 / 312500, 983 / 78125, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 27517 / 50,
        cert := { m := 1100, r := 17 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1046, r := 0, t := 1 }),
        ((3, 11), .pdd (271) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((3, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1046, r := 0, t := 1 }),
        ((5, 8), .pdd (2990) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 9), .pdd (1860) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 10), .pdd (1300) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((6, 7), .pdd (11400) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 8), .pdd (6000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 9), .pdd (3740) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 10), .pdd (2610) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 6), .pdd (74100) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 7), .pdd (29600) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 8), .pdd (15600) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 9), .pdd (9730) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 5), .pdd (1201400) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 6), .pdd (293000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 7), .pdd (117000) { m := 1050, r := 0, t := 1 } 525 0 0 1)
      ]
    },
    {
      lamPrev := 991740000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 1 / 80, 1 / 50, 13 / 400, 93 / 2000, 59 / 1000, 137 / 2000, 19 / 250, 91 / 1000, 199 / 2000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 5039 / 10000000, 9749 / 10000000, 3331 / 2000000, 22207 / 10000000, 2961 / 1000000, 987 / 250000, 52641 / 10000000, 70189 / 10000000, 46793 / 5000000, 62391 / 5000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 27283 / 50,
        cert := { m := 1091, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1046, r := 0, t := 1 }),
        ((3, 11), .pdd (272) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((3, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1046, r := 0, t := 1 }),
        ((4, 9), .pdd (1100) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((4, 10), .pdd (753) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((4, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((5, 8), .pdd (3440) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 9), .pdd (2100) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 10), .pdd (1440) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((6, 7), .pdd (13300) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 8), .pdd (6810) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 9), .pdd (4160) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 10), .pdd (2840) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 6), .pdd (74200) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 7), .pdd (28500) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 8), .pdd (14600) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 9), .pdd (8910) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 5), .pdd (1210000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 6), .pdd (281000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 7), .pdd (108000) { m := 1050, r := 0, t := 1 } 525 0 0 1)
      ]
    },
    {
      lamPrev := 552380000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 1 / 80, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 19 / 250, 199 / 2000, 199 / 2000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 5039 / 10000000, 12417 / 10000000, 4139 / 2500000, 883 / 400000, 14717 / 5000000, 19623 / 5000000, 52329 / 10000000, 17443 / 2500000, 9303 / 1000000, 124041 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 5441 / 10,
        cert := { m := 1088, r := 1 / 5, t := 4 }
      },
      closures := [
        ((3, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1046, r := 0, t := 1 }),
        ((4, 9), .pdd (1120) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((4, 10), .pdd (754) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((4, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((7, 6), .pdd (76200) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 7), .pdd (28200) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 8), .pdd (14000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((7, 9), .pdd (8360) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 5), .pdd (1270000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 6), .pdd (278000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((9, 7), .pdd (103000) { m := 1050, r := 0, t := 1 } 525 0 0 1)
      ]
    },
    {
      lamPrev := 454860000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 27 / 2000, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 19 / 250, 199 / 2000, 199 / 2000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 6079 / 10000000, 3097 / 2500000, 8259 / 5000000, 881 / 400000, 29367 / 10000000, 39157 / 10000000, 5221 / 1000000, 34807 / 5000000, 92819 / 10000000, 123759 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 54277 / 100,
        cert := { m := 1085, r := 27 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1046, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1046, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 384870000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 7 / 500, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 153 / 2000, 199 / 2000, 199 / 2000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 6629 / 10000000, 6187 / 5000000, 16499 / 10000000, 21999 / 10000000, 29333 / 10000000, 39111 / 10000000, 13037 / 2500000, 69531 / 10000000, 23177 / 2500000, 123611 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 13554 / 25,
        cert := { m := 1084, r := 8 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1046, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1046, r := 0, t := 1 }),
        ((8, 5), .pdd (1203000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 6), .pdd (255000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 7), .pdd (92100) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 8), .pdd (45000) { m := 1050, r := 0, t := 1 } 525 0 0 1)
      ]
    },
    {
      lamPrev := 356690000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 29 / 2000, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 31 / 400, 199 / 2000, 199 / 2000, 27 / 250, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 7199 / 10000000, 5919 / 5000000, 4137 / 2500000, 1379 / 625000, 29419 / 10000000, 19613 / 5000000, 26151 / 5000000, 69737 / 10000000, 92983 / 10000000, 61989 / 5000000, 165319 / 5000000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 5417 / 10,
        cert := { m := 1083, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1046, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1046, r := 0, t := 1 }),
        ((8, 5), .pdd (1210000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 6), .pdd (255000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 7), .pdd (91500) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 8), .pdd (44500) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((11, 4), .pdd (129000000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((11, 5), .pdd (9130000) { m := 1050, r := 0, t := 1 } 525 0 0 1)
      ]
    },
    {
      lamPrev := 336680000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 29 / 2000, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 157 / 2000, 199 / 2000, 199 / 2000, 219 / 2000, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 7199 / 10000000, 5919 / 5000000, 2129 / 1250000, 2271 / 1000000, 757 / 250000, 20187 / 5000000, 6729 / 1250000, 2243 / 312500, 47851 / 5000000, 127603 / 10000000, 31759 / 1000000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 54017 / 100,
        cert := { m := 1080, r := 17 / 50, t := 4 }
      },
      closures := [
        ((8, 5), .pdd (1210000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 6), .pdd (252000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 7), .pdd (90400) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 8), .pdd (43800) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((11, 4), .pdd (127700000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((11, 5), .pdd (8940000) { m := 1050, r := 0, t := 1 } 525 0 0 1)
      ]
    },
    {
      lamPrev := 278300000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 31 / 2000, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 163 / 2000, 199 / 2000, 199 / 2000, 113 / 1000, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 4079 / 5000000, 5439 / 5000000, 18187 / 10000000, 97 / 40000, 16167 / 5000000, 5389 / 1250000, 57483 / 10000000, 19161 / 2500000, 6387 / 625000, 2129 / 156250, 286443 / 10000000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 53647 / 100,
        cert := { m := 1072, r := 47 / 50, t := 6 }
      },
      closures := [
        ((2, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1046, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1046, r := 0, t := 1 }),
        ((8, 5), .pdd (1210000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 6), .pdd (248000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 7), .pdd (87800) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 8), .pdd (42200) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((11, 4), .pdd (129000000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((11, 5), .pdd (8820000) { m := 1050, r := 0, t := 1 } 525 0 0 1)
      ]
    },
    {
      lamPrev := 175300000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 17 / 1000, 23 / 1000, 73 / 2000, 51 / 1000, 121 / 2000, 303 / 4000, 179 / 2000, 199 / 2000, 199 / 2000, 123 / 1000, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [2249 / 10000000, 8103 / 10000000, 2701 / 2500000, 3849 / 2000000, 1283 / 500000, 17107 / 5000000, 45619 / 10000000, 30413 / 5000000, 40551 / 5000000, 108137 / 10000000, 85967 / 5000000, 114623 / 5000000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 52837 / 100,
        cert := { m := 1056, r := 37 / 50, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 1046, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1046, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1046, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1046, r := 0, t := 1 }),
        ((3, 10), .pdd (514) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((3, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1046, r := 0, t := 1 }),
        ((5, 7), .pdd (11400) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 8), .pdd (5370) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 9), .pdd (3060) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 10), .pdd (1990) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((6, 6), .pdd (73600) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 7), .pdd (25200) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 8), .pdd (11900) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 9), .pdd (6760) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 10), .pdd (4380) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 5), .pdd (1204000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 6), .pdd (237000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 7), .pdd (81300) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((8, 8), .pdd (38200) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((11, 4), .pdd (129000000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((11, 5), .pdd (8240000) { m := 1050, r := 0, t := 1 } 525 0 0 1)
      ]
    },
    {
      lamPrev := 63679000000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 17 / 1000, 29 / 1000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 199 / 2000, 229 / 2000, 27 / 200, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [2889 / 10000000, 8669 / 10000000, 1 / 640, 10417 / 5000000, 27779 / 10000000, 37039 / 10000000, 24693 / 5000000, 65849 / 10000000, 87799 / 10000000, 58533 / 5000000, 19511 / 1250000, 104059 / 5000000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 25999 / 50,
        cert := { m := 1039, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .dmax { m := 1046, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1046, r := 0, t := 1 }),
        ((3, 10), .pdd (535) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((3, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1046, r := 0, t := 1 }),
        ((4, 8), .pdd (3400) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((4, 9), .pdd (1870) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((4, 10), .pdd (1170) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((4, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1046, r := 0, t := 1 }),
        ((5, 7), .pdd (16800) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 8), .pdd (7520) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 9), .pdd (4120) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 10), .pdd (2590) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((5, 11), .dmax { m := 1046, r := 0, t := 1 }),
        ((6, 6), .pdd (108000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 7), .pdd (34800) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 8), .pdd (15500) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 9), .pdd (8500) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((6, 10), .pdd (5340) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((10, 4), .pdd (129000000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((10, 5), .pdd (7170000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((10, 6), .pdd (1280000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((11, 4), .pdd (183000000) { m := 1050, r := 0, t := 1 } 525 0 0 1),
        ((11, 5), .pdd (10200000) { m := 1050, r := 0, t := 1 } 525 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_m2_r0_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_mid2_sixteen_W_P (some B_mid1_sixteen_W_P) caps_16_w8_1 chain_16_P_m2_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_sixteen_W_P_m2
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_sixteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 16 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_sixteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_sixteen_W_P primes_sixteen_W_P
    460 0 0 1 modulus_sixteen_W_P primes_sixteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_sixteen_W_P.toFinset, q) = NQ_sixteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_sixteen_W_P_eq.symm)
  have hdvd : 12252240 * NQ_sixteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_16_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 16) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_sixteen_W_P) (Q := primes_sixteen_W_P.toFinset) (facs := facsBase16)
    (tab := GcdShiftGen.dmaxTable 16) (Mn := StagedCells.sharpM_16)
    (B_mid := B_mid2_sixteen_W_P) (H0 := 1320) (B_prior := (some B_mid1_sixteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_16_ok hdvd GcdShiftGen.checkDmaxTable_16_ok sharpM_16_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_sixteen_W_P_m1 hprev hprime_divs v hv hprim) (by norm_num)
    caps_16_w8_1 chain_16_P_m2_r0
    rfl (by norm_num [chain_16_P_m2_r0]) rfl (by norm_num [chain_16_P_m2_r0])
    (fun k₀ hmax => h0_shape_sixteen_1320 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_16_P_m2_r0, caps_16_w8_1] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w8_1_ok j hj1 hjle R hR0
        (by simpa [caps_16_w8_1] using hRle) (by simpa [caps_16_w8_1] using hcap_ne) s hs)
    chain_16_P_m2_r0_ok

def B_mid3_sixteen_W_P : ℚ := 493

def chain_16_P_m3_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 1448960 / 2009,
  Dcell := 283,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000],
    B' := 28539 / 50,
    cert := { m := 1141, r := 14 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 3888000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 13 / 1000, 9 / 400, 73 / 2000, 93 / 2000, 57 / 1000, 59 / 1000, 19 / 250, 10 / 119, 11 / 102],
        ds := [27 / 500000, 1919 / 10000000, 2149 / 5000000, 843 / 625000, 3671 / 2000000, 12237 / 5000000, 32633 / 10000000, 43511 / 10000000, 959 / 156250, 16367 / 2000000, 182721 / 10000000],
        B' := 27909 / 50,
        cert := { m := 1116, r := 9 / 25, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (137) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 11), .pdd (328) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((5, 9), .pdd (866) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 10), .pdd (677) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 11), .pdd (572) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 8), .pdd (2570) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 9), .pdd (1850) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 10), .pdd (1450) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 7), .pdd (8260) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 8), .pdd (5240) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 9), .pdd (3780) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 7), .pdd (24100) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 8), .pdd (15300) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 6), .pdd (68400) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 7), .pdd (35100) { m := 1046, r := 0, t := 1 } 523 0 0 1)
      ]
    },
    {
      lamPrev := 804760000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 17 / 1000, 29 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 3 / 40, 19 / 250, 23 / 250, 11 / 102],
        ds := [27 / 500000, 2349 / 10000000, 8669 / 10000000, 15837 / 10000000, 21117 / 10000000, 7039 / 2500000, 18771 / 5000000, 50057 / 10000000, 66743 / 10000000, 50173 / 5000000, 26759 / 2000000],
        B' := 54537 / 100,
        cert := { m := 1090, r := 37 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 12), .pdd (149) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 10), .pdd (423) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 11), .pdd (343) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((7, 7), .pdd (14200) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 8), .pdd (8360) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 9), .pdd (5670) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 6), .pdd (49900) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 7), .pdd (23100) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 8), .pdd (13500) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((10, 5), .pdd (735000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((10, 6), .pdd (221000) { m := 1046, r := 0, t := 1 } 523 0 0 1)
      ]
    },
    {
      lamPrev := 162310000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 19 / 1000, 61 / 2000, 93 / 2000, 59 / 1000, 33 / 500, 19 / 250, 11 / 125, 199 / 2000, 11 / 102],
        ds := [27 / 500000, 2349 / 10000000, 2887 / 2500000, 16713 / 10000000, 5571 / 2500000, 29713 / 10000000, 19809 / 5000000, 6603 / 1250000, 70433 / 10000000, 93911 / 10000000, 25043 / 2000000],
        B' := 13539 / 25,
        cert := { m := 1083, r := 3 / 25, t := 2 }
      },
      closures := [
        ((3, 11), .pdd (226) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((3, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 9), .pdd (872) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 10), .pdd (618) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 11), .pdd (481) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((5, 8), .pdd (2390) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 9), .pdd (1520) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 10), .pdd (1080) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((6, 7), .pdd (8740) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 8), .pdd (4730) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 9), .pdd (3020) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 10), .pdd (2140) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 6), .pdd (49400) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 7), .pdd (20500) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 8), .pdd (11100) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 9), .pdd (7090) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 6), .pdd (101000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 7), .pdd (42200) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 8), .pdd (22900) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 5), .pdd (733000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 6), .pdd (190000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 7), .pdd (78900) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((10, 5), .pdd (1370000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((10, 6), .pdd (355000) { m := 1046, r := 0, t := 1 } 523 0 0 1)
      ]
    },
    {
      lamPrev := 100730000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 19 / 2000, 43 / 2000, 17 / 500, 93 / 2000, 59 / 1000, 29 / 400, 19 / 250, 191 / 2000, 199 / 2000, 11 / 102],
        ds := [27 / 500000, 3069 / 10000000, 1561 / 1250000, 16651 / 10000000, 11101 / 5000000, 29603 / 10000000, 39471 / 10000000, 52629 / 10000000, 70173 / 10000000, 18713 / 2000000, 62377 / 5000000],
        B' := 53903 / 100,
        cert := { m := 1078, r := 3 / 50, t := 2 }
      },
      closures := [
        ((2, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 11), .pdd (224) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((3, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 9), .pdd (869) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 10), .pdd (606) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 11), .pdd (467) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((7, 6), .pdd (49000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 7), .pdd (19700) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 8), .pdd (10400) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 9), .pdd (6530) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 5), .pdd (740000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 6), .pdd (183000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 7), .pdd (73800) { m := 1046, r := 0, t := 1 } 523 0 0 1)
      ]
    },
    {
      lamPrev := 73434000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 21 / 2000, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 19 / 250, 199 / 2000, 199 / 2000, 11 / 102],
        ds := [27 / 500000, 967 / 2500000, 12467 / 10000000, 16623 / 10000000, 5541 / 2500000, 29553 / 10000000, 9851 / 2500000, 52539 / 10000000, 17513 / 2500000, 93403 / 10000000, 62269 / 5000000],
        B' := 5373 / 10,
        cert := { m := 1074, r := 3 / 5, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 11), .pdd (232) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((3, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 9), .pdd (868) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 10), .pdd (600) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 11), .pdd (458) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((7, 6), .pdd (51000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 7), .pdd (20100) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 8), .pdd (10500) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 9), .pdd (6470) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 5), .pdd (776000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 6), .pdd (187000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 7), .pdd (73600) { m := 1046, r := 0, t := 1 } 523 0 0 1)
      ]
    },
    {
      lamPrev := 59168000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 11 / 1000, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 19 / 250, 199 / 2000, 199 / 2000, 11 / 102],
        ds := [27 / 500000, 2149 / 5000000, 2491 / 2000000, 16607 / 10000000, 22143 / 10000000, 1181 / 400000, 39367 / 10000000, 5249 / 1000000, 69987 / 10000000, 23329 / 2500000, 62211 / 5000000],
        B' := 53653 / 100,
        cert := { m := 1073, r := 3 / 50, t := 2 }
      },
      closures := [
        ((2, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 986, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 53702000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 23 / 2000, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 19 / 250, 199 / 2000, 199 / 2000, 11 / 102],
        ds := [27 / 500000, 1187 / 2500000, 12443 / 10000000, 16591 / 10000000, 11061 / 5000000, 3687 / 1250000, 1229 / 312500, 26219 / 5000000, 34959 / 5000000, 3729 / 400000, 1243 / 100000],
        B' := 2679 / 5,
        cert := { m := 1071, r := 3 / 5, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 986, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 49041000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 23 / 2000, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 77 / 1000, 199 / 2000, 199 / 2000, 27 / 250],
        ds := [27 / 500000, 1187 / 2500000, 39 / 31250, 26 / 15625, 22187 / 10000000, 29583 / 10000000, 9861 / 2500000, 52593 / 10000000, 17531 / 2500000, 93499 / 10000000, 62333 / 5000000],
        B' := 53559 / 100,
        cert := { m := 1071, r := 9 / 50, t := 2 }
      },
      closures := [
        ((8, 5), .pdd (738000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 6), .pdd (171000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 7), .pdd (65700) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 8), .pdd (33500) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((11, 4), .pdd (66400000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((11, 5), .pdd (5470000) { m := 1046, r := 0, t := 1 } 523 0 0 1)
      ]
    },
    {
      lamPrev := 47758000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 3 / 250, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 31 / 400, 199 / 2000, 199 / 2000, 217 / 2000],
        ds := [27 / 500000, 2609 / 5000000, 1573 / 1250000, 16779 / 10000000, 5593 / 2500000, 2983 / 1000000, 19887 / 5000000, 6629 / 1250000, 7071 / 1000000, 94281 / 10000000, 125709 / 10000000],
        B' := 53423 / 100,
        cert := { m := 1068, r := 23 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((8, 5), .pdd (736000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 6), .pdd (170000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 7), .pdd (65200) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 8), .pdd (33200) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((11, 4), .pdd (66400000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((11, 5), .pdd (5450000) { m := 1046, r := 0, t := 1 } 523 0 0 1)
      ]
    },
    {
      lamPrev := 40322000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 2 / 25, 199 / 2000, 199 / 2000, 14 / 125],
        ds := [27 / 500000, 1427 / 2500000, 6703 / 5000000, 143 / 80000, 11917 / 5000000, 31779 / 10000000, 10593 / 2500000, 56497 / 10000000, 7533 / 1000000, 2511 / 250000, 837 / 62500],
        B' := 13224 / 25,
        cert := { m := 1057, r := 23 / 25, t := 6 }
      },
      closures := [
        ((2, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((8, 5), .pdd (740000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 6), .pdd (168000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 7), .pdd (63800) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 8), .pdd (32200) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((11, 4), .pdd (66200000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((11, 5), .pdd (5310000) { m := 1046, r := 0, t := 1 } 523 0 0 1)
      ]
    },
    {
      lamPrev := 20855000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 1 / 80, 3 / 125, 73 / 2000, 103 / 2000, 31 / 500, 303 / 4000, 179 / 2000, 199 / 2000, 199 / 2000, 253 / 2000],
        ds := [809 / 10000000, 5439 / 10000000, 14451 / 10000000, 19269 / 10000000, 6423 / 2500000, 2141 / 625000, 1827 / 400000, 609 / 100000, 81201 / 10000000, 108269 / 10000000, 48811 / 2000000],
        B' := 51651 / 100,
        cert := { m := 1033, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 10), .pdd (404) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((3, 11), .pdd (298) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((3, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((5, 7), .pdd (8390) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 8), .pdd (4100) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 9), .pdd (2410) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 10), .pdd (1600) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((6, 6), .pdd (49300) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 7), .pdd (17900) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 8), .pdd (8750) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 9), .pdd (5140) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 10), .pdd (3420) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 5), .pdd (782000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 6), .pdd (167000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 7), .pdd (60700) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 8), .pdd (29600) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((11, 4), .pdd (65700000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((11, 5), .pdd (4800000) { m := 1046, r := 0, t := 1 } 523 0 0 1)
      ]
    },
    {
      lamPrev := 4397300000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 3 / 200, 29 / 1000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 209 / 2000, 491 / 4000, 27 / 200],
        ds := [1209 / 10000000, 7789 / 10000000, 487 / 250000, 12987 / 5000000, 4329 / 1250000, 1443 / 312500, 61569 / 10000000, 82093 / 10000000, 54729 / 5000000, 18243 / 1250000, 6081 / 312500],
        B' := 12328 / 25,
        cert := { m := 986, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 12), .pdd (153 / 2) { m := 1033, r := 0, t := 1 } 517 1 4 10),
        ((2, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 10), .pdd (255) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((3, 11), .pdd (194) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((3, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 8), .pdd (1320) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((4, 9), .pdd (812) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((4, 10), .pdd (559) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((4, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((6, 6), .pdd (29100) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((6, 7), .pdd (11500) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((6, 8), .pdd (6010) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((6, 9), .pdd (3700) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((6, 10), .pdd (2550) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((9, 4), .pdd (7600000) { m := 1033, r := 0, t := 1 } 517 8 6 100),
        ((9, 5), .pdd (711000) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((9, 6), .pdd (175000) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((9, 7), .pdd (69600) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((10, 4), .pdd (11700000) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((10, 5), .pdd (1100000) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((10, 6), .pdd (270000) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((11, 4), .pdd (21100000) { m := 1033, r := 0, t := 1 } 517 0 0 1),
        ((11, 5), .pdd (1980000) { m := 1033, r := 0, t := 1 } 517 0 0 1)
      ]
    },
    {
      lamPrev := 236400000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200, 491 / 4000, 23 / 160],
        ds := [2889 / 10000000, 6959 / 5000000, 2101 / 1000000, 14501 / 5000000, 3867 / 1000000, 1289 / 250000, 68747 / 10000000, 91663 / 10000000, 61109 / 5000000, 81479 / 5000000, 223837 / 10000000],
        B' := 47361 / 100,
        cert := { m := 947, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 11), .pdd (161 / 10) { m := 986, r := 0, t := 1 } 494 0 0 1),
        ((2, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 9), .pdd (521 / 10) { m := 986, r := 0, t := 1 } 494 0 0 1),
        ((3, 10), .pdd (443 / 10) { m := 986, r := 0, t := 1 } 494 0 0 1),
        ((3, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((9, 4), .pdd (47100) { m := 986, r := 0, t := 1 } 494 0 0 1),
        ((9, 5), .pdd (15700) { m := 986, r := 0, t := 1 } 494 0 0 1),
        ((9, 6), .pdd (8250) { m := 986, r := 0, t := 1 } 494 0 0 1),
        ((9, 7), .pdd (5440) { m := 986, r := 0, t := 1 } 494 0 0 1),
        ((11, 3), .pdd (819000) { m := 986, r := 0, t := 1 } 494 0 0 1),
        ((11, 4), .pdd (104000) { m := 986, r := 0, t := 1 } 494 0 0 1),
        ((11, 5), .pdd (34700) { m := 986, r := 0, t := 1 } 494 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_m3_i0_r4_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_mid3_sixteen_W_P (some B_mid2_sixteen_W_P) caps_16_w8_1 chain_16_P_m3_i0_r4 = true := by
  decide +kernel

def chain_16_P_m3_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 819200 / 59,
  Dcell := 4240,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
    B' := 28121 / 50,
    cert := { m := 1124, r := 21 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1064400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 17 / 1000, 27 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 133 / 2000, 19 / 250, 10 / 119],
        ds := [27 / 500000, 2349 / 10000000, 8669 / 10000000, 3477 / 2500000, 1159 / 625000, 12363 / 5000000, 32969 / 10000000, 43959 / 10000000, 58613 / 10000000, 78151 / 10000000],
        B' := 13569 / 25,
        cert := { m := 1085, r := 13 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 12), .pdd (138) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 10), .pdd (409) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 11), .pdd (350) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((5, 9), .pdd (1130) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 10), .pdd (919) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((6, 8), .pdd (3440) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 9), .pdd (2420) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 10), .pdd (1960) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 7), .pdd (10600) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 8), .pdd (6460) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 9), .pdd (4530) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 6), .pdd (49500) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 7), .pdd (24100) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 8), .pdd (14600) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 6), .pdd (101000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 7), .pdd (49100) { m := 1046, r := 0, t := 1 } 523 0 0 1)
      ]
    },
    {
      lamPrev := 91079000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 19 / 2000, 11 / 500, 63 / 2000, 93 / 2000, 59 / 1000, 27 / 400, 19 / 250, 9 / 100, 199 / 2000],
        ds := [27 / 500000, 3069 / 10000000, 14549 / 10000000, 19399 / 10000000, 12933 / 5000000, 4311 / 1250000, 1437 / 312500, 61313 / 10000000, 81751 / 10000000, 54501 / 5000000],
        B' := 12946 / 25,
        cert := { m := 1035, r := 17 / 25, t := 6 }
      },
      closures := [
        ((2, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 11), .pdd (222) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((3, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 9), .pdd (871) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 10), .pdd (656) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 11), .pdd (527) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((5, 8), .pdd (2490) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 9), .pdd (1590) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 10), .pdd (1200) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((6, 7), .pdd (9170) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 8), .pdd (4940) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 9), .pdd (3150) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 10), .pdd (2370) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 6), .pdd (49400) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 7), .pdd (20400) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 8), .pdd (11000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 9), .pdd (7000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 6), .pdd (107000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 7), .pdd (44300) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 8), .pdd (23800) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 5), .pdd (730000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 6), .pdd (187000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 7), .pdd (77100) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((10, 5), .pdd (1460000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((10, 6), .pdd (375000) { m := 1046, r := 0, t := 1 } 523 0 0 1)
      ]
    },
    {
      lamPrev := 4044700000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 31 / 2000, 29 / 1000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 199 / 2000, 491 / 4000],
        ds := [1209 / 10000000, 8399 / 10000000, 9919 / 5000000, 26451 / 10000000, 8817 / 2500000, 1881 / 400000, 627 / 100000, 83601 / 10000000, 111469 / 10000000, 206671 / 10000000],
        B' := 24043 / 50,
        cert := { m := 961, r := 18 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 12), .pdd (424 / 5) { m := 1035, r := 17 / 25, t := 4 } 518 2 8 100),
        ((2, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 10), .pdd (285) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((3, 11), .pdd (223) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((3, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 8), .pdd (1390) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((4, 9), .pdd (853) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((4, 10), .pdd (623) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((4, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((5, 7), .pdd (5940) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((5, 8), .pdd (3060) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((5, 9), .pdd (1890) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((5, 10), .pdd (1380) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((5, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((6, 6), .pdd (31300) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((6, 7), .pdd (12300) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((6, 8), .pdd (6320) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((6, 9), .pdd (3890) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((6, 10), .pdd (2840) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((7, 6), .pdd (60300) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((7, 7), .pdd (23600) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((7, 8), .pdd (12200) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((7, 9), .pdd (7480) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((8, 5), .pdd (457000) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((8, 6), .pdd (110000) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((8, 7), .pdd (43000) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((8, 8), .pdd (22200) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((9, 5), .pdd (917000) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((9, 6), .pdd (220000) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((9, 7), .pdd (86300) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((10, 4), .pdd (13500000) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((10, 5), .pdd (1210000) { m := 1035, r := 0, t := 1 } 518 0 0 1),
        ((10, 6), .pdd (291000) { m := 1035, r := 0, t := 1 } 518 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_m3_i0_r5_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_mid3_sixteen_W_P (some B_mid2_sixteen_W_P) caps_16_w8_1 chain_16_P_m3_i0_r5 = true := by
  decide +kernel

def chain_16_P_m3_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 375956480 / 1211,
  Dcell := 73429,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000],
    B' := 551,
    cert := { m := 1102, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 197750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 9 / 500, 29 / 1000, 1 / 25, 49 / 1000, 59 / 1000, 19 / 250, 19 / 250],
        ds := [27 / 500000, 2349 / 10000000, 2517 / 2500000, 1967 / 1250000, 10491 / 5000000, 3497 / 1250000, 18651 / 5000000, 49737 / 10000000, 66317 / 10000000],
        B' := 13042 / 25,
        cert := { m := 1043, r := 9 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 11), .pdd (223) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((3, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 10), .pdd (585) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 11), .pdd (480) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((5, 8), .pdd (2270) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 9), .pdd (1600) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 10), .pdd (1240) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((6, 7), .pdd (8270) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 8), .pdd (5090) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 9), .pdd (3610) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 10), .pdd (2790) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 7), .pdd (17300) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 8), .pdd (10700) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 9), .pdd (7550) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 6), .pdd (60300) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 7), .pdd (27000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 8), .pdd (16600) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 6), .pdd (179000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((9, 7), .pdd (80100) { m := 1046, r := 0, t := 1 } 523 0 0 1)
      ]
    },
    {
      lamPrev := 5059300000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 27 / 2000, 29 / 1000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 199 / 2000],
        ds := [1209 / 10000000, 6079 / 10000000, 19957 / 10000000, 2661 / 1000000, 35481 / 10000000, 11827 / 2500000, 31539 / 5000000, 10513 / 1250000, 112139 / 10000000],
        B' := 47693 / 100,
        cert := { m := 953, r := 43 / 50, t := 6 }
      },
      closures := [
        ((1, 15), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 12), .pdd (123) { m := 1043, r := 0, t := 1 } 522 1 3 10),
        ((2, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 10), .pdd (399) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((3, 11), .pdd (302) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((3, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 8), .pdd (1990) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((4, 9), .pdd (1250) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((4, 10), .pdd (873) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((4, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((5, 7), .pdd (8310) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((5, 8), .pdd (4390) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((5, 9), .pdd (2750) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((5, 10), .pdd (1930) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((5, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((6, 6), .pdd (47000) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((6, 7), .pdd (17100) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((6, 8), .pdd (9050) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((6, 9), .pdd (5680) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((6, 10), .pdd (3980) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((7, 6), .pdd (90400) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((7, 7), .pdd (33000) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((7, 8), .pdd (17400) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((7, 9), .pdd (10900) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((8, 5), .pdd (761000) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((8, 6), .pdd (165000) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((8, 7), .pdd (60100) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((8, 8), .pdd (31700) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((9, 5), .pdd (1530000) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((9, 6), .pdd (330000) { m := 1043, r := 0, t := 1 } 522 0 0 1),
        ((9, 7), .pdd (121000) { m := 1043, r := 0, t := 1 } 522 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_m3_i0_r6_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_mid3_sixteen_W_P (some B_mid2_sixteen_W_P) caps_16_w8_1 chain_16_P_m3_i0_r6 = true := by
  decide +kernel

def chain_16_P_m3_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 2255738880 / 373,
  Dcell := 1101435,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000],
    B' := 53457 / 100,
    cert := { m := 1069, r := 7 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 19520000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 1 / 80, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 19 / 250],
        ds := [639 / 10000000, 5609 / 10000000, 6999 / 5000000, 10929 / 5000000, 5829 / 2000000, 1943 / 500000, 25907 / 5000000, 34543 / 5000000],
        B' := 48121 / 100,
        cert := { m := 962, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 11), .pdd (314) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((3, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 9), .pdd (1110) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 10), .pdd (801) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((5, 8), .pdd (3860) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 9), .pdd (2500) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 10), .pdd (1800) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((6, 7), .pdd (13800) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 8), .pdd (7640) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 9), .pdd (4950) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 10), .pdd (3560) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 6), .pdd (54500) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 7), .pdd (23200) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 8), .pdd (12800) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((7, 9), .pdd (8300) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 6), .pdd (157000) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 7), .pdd (66800) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((8, 8), .pdd (36900) { m := 1046, r := 0, t := 1 } 523 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_m3_i0_r7_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_mid3_sixteen_W_P (some B_mid2_sixteen_W_P) caps_16_w8_1 chain_16_P_m3_i0_r7 = true := by
  decide +kernel

def chain_16_P_m3_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 278151833600 / 1427,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000],
    B' := 12962 / 25,
    cert := { m := 1036, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1999500000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 17 / 1000, 59 / 2000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000],
        ds := [1209 / 10000000, 2587 / 2500000, 11301 / 5000000, 3767 / 1250000, 20091 / 5000000, 53577 / 10000000, 71437 / 10000000],
        B' := 44509 / 100,
        cert := { m := 890, r := 9 / 50, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 12), .pdd (961 / 10) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((2, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 9), .pdd (494) { m := 1036, r := 9 / 10, t := 2 } 519 1 5 10),
        ((3, 10), .pdd (351) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((3, 11), .pdd (269) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((3, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 8), .pdd (1720) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((4, 9), .pdd (1100) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((4, 10), .pdd (784) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((4, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((5, 7), .pdd (6980) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((5, 8), .pdd (3800) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((5, 9), .pdd (2430) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((5, 10), .pdd (1730) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((5, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((6, 6), .pdd (34300) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((6, 7), .pdd (14400) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((6, 8), .pdd (7850) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((6, 9), .pdd (5020) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((6, 10), .pdd (3570) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((7, 6), .pdd (66100) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((7, 7), .pdd (27700) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((7, 8), .pdd (15100) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((7, 9), .pdd (9660) { m := 1036, r := 0, t := 1 } 519 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_m3_i0_r8_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_mid3_sixteen_W_P (some B_mid2_sixteen_W_P) caps_16_w8_1 chain_16_P_m3_i0_r8 = true := by
  decide +kernel

def chain_16_P_m3_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 787320000000000 / 2171,
  Dcell := 38443359375,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000],
    B' := 53129 / 100,
    cert := { m := 1062, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 7538000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 1 / 80, 57 / 2000, 3 / 80, 103 / 2000, 59 / 1000],
        ds := [1209 / 10000000, 5039 / 10000000, 4103 / 2000000, 13677 / 5000000, 36473 / 10000000, 48631 / 10000000],
        B' := 11866 / 25,
        cert := { m := 949, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 10), .pdd (4033 / 10) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((3, 11), .pdd (305) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((3, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 8), .pdd (2240) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 9), .pdd (1400) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 10), .pdd (983) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((4, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 986, r := 0, t := 1 }),
        ((5, 7), .pdd (8260) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 8), .pdd (4370) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 9), .pdd (2740) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 10), .pdd (1920) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((5, 11), .dmax { m := 986, r := 0, t := 1 }),
        ((6, 7), .pdd (19600) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 8), .pdd (10300) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 9), .pdd (6480) { m := 1046, r := 0, t := 1 } 523 0 0 1),
        ((6, 10), .pdd (4540) { m := 1046, r := 0, t := 1 } 523 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_m3_i0_r9_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_mid3_sixteen_W_P (some B_mid2_sixteen_W_P) caps_16_w8_1 chain_16_P_m3_i0_r9 = true := by
  decide +kernel

private def Wlo_16_P_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_16_P_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 8

private def capsOf_16_P_m3 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_16_w8_1

private def chainOf_16_P_m3 (iv : Fin 1) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_16_P_m3_i0_r4
  | _, 1 => chain_16_P_m3_i0_r5
  | _, 2 => chain_16_P_m3_i0_r6
  | _, 3 => chain_16_P_m3_i0_r7
  | _, 4 => chain_16_P_m3_i0_r8
  | _, _ => chain_16_P_m3_i0_r9

private def ivList_16_P_m3 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_sixteen_W_P_m3
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_sixteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 16 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid3_sixteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_sixteen_W_P primes_sixteen_W_P
    460 0 0 1 modulus_sixteen_W_P primes_sixteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_sixteen_W_P.toFinset, q) = NQ_sixteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_sixteen_W_P_eq.symm)
  have hdvd : 12252240 * NQ_sixteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_16_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 16) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_sixteen_W_P) (Q := primes_sixteen_W_P.toFinset) (facs := facsBase16)
    (tab := GcdShiftGen.dmaxTable 16) (Mn := StagedCells.sharpM_16)
    (B_mid := B_mid3_sixteen_W_P) (B_prior := (some B_mid2_sixteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_16_ok hdvd GcdShiftGen.checkDmaxTable_16_ok sharpM_16_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_sixteen_W_P_m2 hprev hprime_divs v hv hprim)
    ivList_16_P_m3 Wlo_16_P_m3 Whi_16_P_m3 capsOf_16_P_m3 (fun _ => Fin 6) chainOf_16_P_m3
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_16_P_m3], by norm_num [Wlo_16_P_m3]; linarith, by norm_num [Whi_16_P_m3]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 16 := by
      have h := LonelyRunner.rieszDelta_sixteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 16) (r_hi := 9) (by omega) hδ
      scCap16 38443359375 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap16 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap16 r a ≤ (chainOf_16_P_m3 iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap16 4 a ≤ 283 := scCap16_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap16 5 a ≤ 4240 := scCap16_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap16 6 a ≤ 73429 := scCap16_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap16 7 a ≤ 1101435 := scCap16_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap16 8 a ≤ 27163265 := scCap16_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap16 9 a ≤ 38443359375 := scCap16_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_16_P_m3 iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 16) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_16_P_m3 iv ⟨5, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_16_P_m3 iv ⟨5, by omega⟩).Dcell = 38443359375 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_16_P_m3 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_16_P_m3_i0_r4 from rfl]; dsimp only [chain_16_P_m3_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2009 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P_m3 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_16_P_m3_i0_r5 from rfl]; dsimp only [chain_16_P_m3_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (3127 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P_m3 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_16_P_m3_i0_r6 from rfl]; dsimp only [chain_16_P_m3_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1211 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P_m3 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_16_P_m3_i0_r7 from rfl]; dsimp only [chain_16_P_m3_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (373 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P_m3 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_16_P_m3_i0_r8 from rfl]; dsimp only [chain_16_P_m3_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (1427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P_m3 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_16_P_m3_i0_r9 from rfl]; dsimp only [chain_16_P_m3_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (2171 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w8_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_16_P_m3, caps_16_w8_1] using hRle) (by simpa [capsOf_16_P_m3, caps_16_w8_1] using hcap_ne) s hs
      simpa [Whi_16_P_m3] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_16_P_m3_i0_r4_ok
      · exact chain_16_P_m3_i0_r5_ok
      · exact chain_16_P_m3_i0_r6_ok
      · exact chain_16_P_m3_i0_r7_ok
      · exact chain_16_P_m3_i0_r8_ok
      · exact chain_16_P_m3_i0_r9_ok

def B_mid4_sixteen_W_P : ℚ := 472

def chain_16_P_m4_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 1448960 / 2009,
  Dcell := 283,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000],
    B' := 28539 / 50,
    cert := { m := 1141, r := 14 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 3888000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 7 / 500, 47 / 2000, 73 / 2000, 93 / 2000, 59 / 1000, 131 / 2000, 19 / 250, 10 / 119, 11 / 102],
        ds := [27 / 500000, 1919 / 10000000, 2689 / 5000000, 14099 / 10000000, 18799 / 10000000, 12533 / 5000000, 16711 / 5000000, 44563 / 10000000, 29709 / 5000000, 9903 / 1250000, 182721 / 10000000],
        B' := 55579 / 100,
        cert := { m := 1111, r := 29 / 50, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (224 / 25) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 13), .pdd (52 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 10), .pdd (147 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 11), .pdd (169 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 12), .pdd (199 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 9), .pdd (118 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 10), .pdd (271 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 11), .pdd (313 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 8), .pdd (213 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 9), .pdd (252 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 10), .pdd (58) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 7), .pdd (657 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 8), .pdd (80) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 9), .pdd (189 / 2) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 6), .pdd (123) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 7), .pdd (155) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 8), .pdd (189) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 6), .pdd (241) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 7), .pdd (304) { m := 986, r := 0, t := 1 } 493 0 0 1)
      ]
    },
    {
      lamPrev := 596650000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 17 / 1000, 29 / 1000, 41 / 1000, 107 / 2000, 119 / 2000, 19 / 250, 33 / 400, 199 / 2000, 11 / 102],
        ds := [27 / 500000, 1919 / 10000000, 4549 / 5000000, 841 / 500000, 22427 / 10000000, 29903 / 10000000, 39871 / 10000000, 26581 / 5000000, 70883 / 10000000, 94511 / 10000000, 25203 / 2000000],
        B' := 54467 / 100,
        cert := { m := 1089, r := 17 / 50, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (113 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 13), .dmax { m := 944, r := 0, t := 1 }),
        ((4, 10), .pdd (37 / 2) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 11), .pdd (203 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 12), .pdd (23) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 8), .pdd (157 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 9), .pdd (172 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 10), .pdd (187 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 11), .pdd (206 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 7), .pdd (276 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 8), .pdd (306 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 9), .pdd (336 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 10), .pdd (73) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 6), .pdd (122) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 7), .pdd (136) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 8), .pdd (151) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 9), .pdd (166) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 6), .pdd (194) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 7), .pdd (217) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 8), .pdd (241) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 5), .pdd (405) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 6), .pdd (445) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 7), .pdd (497) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 5), .pdd (618) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 6), .pdd (680) { m := 986, r := 0, t := 1 } 493 0 0 1)
      ]
    },
    {
      lamPrev := 148720000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 43 / 2000, 7 / 200, 93 / 2000, 59 / 1000, 303 / 4000, 19 / 250, 199 / 2000, 199 / 2000, 111 / 1000],
        ds := [27 / 500000, 2349 / 10000000, 2651 / 2000000, 8837 / 5000000, 11783 / 5000000, 15711 / 5000000, 41897 / 10000000, 55863 / 10000000, 18621 / 2500000, 6207 / 625000, 132417 / 10000000],
        B' := 53687 / 100,
        cert := { m := 1073, r := 37 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 11), .pdd (111 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 12), .pdd (61 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 13), .dmax { m := 944, r := 0, t := 1 }),
        ((4, 9), .pdd (201 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 10), .pdd (209 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 11), .pdd (111 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((5, 8), .pdd (409 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 9), .pdd (213 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 10), .pdd (443 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 11), .pdd (471 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 7), .pdd (783 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 8), .pdd (81) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 9), .pdd (843 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 10), .pdd (877 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 6), .pdd (129) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 7), .pdd (131) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 8), .pdd (136) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 9), .pdd (141) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 5), .pdd (489) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 6), .pdd (472) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 7), .pdd (480) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((11, 4), .pdd (2990) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((11, 5), .pdd (2470) { m := 986, r := 0, t := 1 } 493 0 0 1)
      ]
    },
    {
      lamPrev := 56100000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 100, 9 / 400, 73 / 2000, 6 / 125, 59 / 1000, 303 / 4000, 179 / 2000, 199 / 2000, 203 / 2000, 53 / 400],
        ds := [27 / 500000, 1729 / 5000000, 15131 / 10000000, 807 / 400000, 269 / 100000, 35867 / 10000000, 47823 / 10000000, 12753 / 2000000, 4251 / 500000, 113361 / 10000000, 29013 / 1000000],
        B' := 12976 / 25,
        cert := { m := 1038, r := 2 / 25, t := 2 }
      },
      closures := [
        ((2, 13), .pdd (151 / 20) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 14), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 11), .pdd (68 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 12), .pdd (73 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 13), .dmax { m := 944, r := 0, t := 1 }),
        ((4, 9), .pdd (257 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 10), .pdd (259 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 11), .pdd (269 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((5, 7), .pdd (553 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 8), .pdd (109 / 2) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 9), .pdd (109 / 2) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 10), .pdd (551 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 11), .pdd (57) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 5), .pdd (420) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 6), .pdd (371) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 7), .pdd (353) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 8), .pdd (348) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 4), .pdd (3000) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 5), .pdd (2170) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 6), .pdd (1910) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((11, 4), .pdd (2990) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((11, 5), .pdd (2160) { m := 986, r := 0, t := 1 } 493 0 0 1)
      ]
    },
    {
      lamPrev := 6034600000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 3 / 200, 29 / 1000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200, 491 / 4000, 27 / 200],
        ds := [27 / 500000, 4229 / 5000000, 487 / 250000, 12987 / 5000000, 4329 / 1250000, 1443 / 312500, 61569 / 10000000, 82093 / 10000000, 54729 / 5000000, 18243 / 1250000, 6081 / 312500],
        B' := 49891 / 100,
        cert := { m := 997, r := 41 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (893 / 100) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 13), .pdd (919 / 100) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 14), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 10), .pdd (94 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 11), .pdd (92 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 12), .pdd (189 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 13), .dmax { m := 944, r := 0, t := 1 }),
        ((4, 8), .pdd (238 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 9), .pdd (437 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 10), .pdd (411 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 11), .pdd (403 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((5, 7), .pdd (119) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 8), .pdd (105) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 9), .pdd (193 / 2) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 10), .pdd (909 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 11), .dmax { m := 944, r := 0, t := 1 }),
        ((6, 6), .pdd (299) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 7), .pdd (246) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 8), .pdd (217) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 9), .pdd (199) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 10), .pdd (187) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 4), .pdd (4700) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 5), .pdd (2480) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 6), .pdd (1780) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 7), .pdd (1460) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 4), .pdd (7350) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 5), .pdd (3880) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 6), .pdd (2780) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((11, 4), .pdd (13300) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((11, 5), .pdd (7000) { m := 986, r := 0, t := 1 } 493 0 0 1)
      ]
    },
    {
      lamPrev := 487390000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200, 491 / 4000, 23 / 160],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 14501 / 5000000, 3867 / 1000000, 1289 / 250000, 68747 / 10000000, 91663 / 10000000, 61109 / 5000000, 81479 / 5000000, 223837 / 10000000],
        B' := 23983 / 50,
        cert := { m := 959, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 944, r := 0, t := 1 }),
        ((2, 11), .pdd (133 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 12), .pdd (129 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 13), .dmax { m := 944, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 9), .pdd (41) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 10), .pdd (357 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 11), .pdd (164 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 944, r := 0, t := 1 }),
        ((11, 3), .pdd (395000) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((11, 4), .pdd (60600) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((11, 5), .pdd (22500) { m := 986, r := 0, t := 1 } 493 0 0 1)
      ]
    },
    {
      lamPrev := 43971000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200, 491 / 4000, 23 / 160],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14501 / 5000000, 3867 / 1000000, 1289 / 250000, 68747 / 10000000, 91663 / 10000000, 61109 / 5000000, 81479 / 5000000, 223837 / 10000000],
        B' := 2357 / 5,
        cert := { m := 942, r := 4 / 5, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (133 / 50) { m := 959, r := 0, t := 1 } 480 0 0 1),
        ((1, 14), .dmax { m := 944, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 944, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_m4_i0_r4_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_mid4_sixteen_W_P (some B_mid3_sixteen_W_P) caps_16_w8_1 chain_16_P_m4_i0_r4 = true := by
  decide +kernel

def chain_16_P_m4_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 819200 / 59,
  Dcell := 4240,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
    B' := 28121 / 50,
    cert := { m := 1124, r := 21 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1064400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 17 / 1000, 29 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 151 / 2000, 19 / 250, 19 / 200],
        ds := [27 / 500000, 1919 / 10000000, 4549 / 5000000, 15837 / 10000000, 21117 / 10000000, 7039 / 2500000, 18771 / 5000000, 50057 / 10000000, 66743 / 10000000, 129947 / 10000000],
        B' := 53369 / 100,
        cert := { m := 1067, r := 19 / 50, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (979 / 100) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 13), .pdd (111 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 10), .pdd (74 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 11), .pdd (173 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 12), .pdd (199 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 9), .pdd (154 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 10), .pdd (369 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 11), .pdd (431 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 8), .pdd (571 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 9), .pdd (329 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 10), .pdd (394 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 7), .pdd (459 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 8), .pdd (107) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 9), .pdd (123) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 6), .pdd (122) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 7), .pdd (146) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 8), .pdd (170) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 6), .pdd (355) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 7), .pdd (425) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 5), .pdd (406) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 6), .pdd (492) { m := 986, r := 0, t := 1 } 493 0 0 1)
      ]
    },
    {
      lamPrev := 29304000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 3 / 250, 23 / 1000, 73 / 2000, 101 / 2000, 123 / 2000, 303 / 4000, 179 / 2000, 199 / 2000, 211 / 2000],
        ds := [27 / 500000, 2609 / 5000000, 7699 / 5000000, 21771 / 10000000, 29029 / 10000000, 19353 / 5000000, 6451 / 1250000, 68811 / 10000000, 22937 / 2500000, 122331 / 10000000],
        B' := 12667 / 25,
        cert := { m := 1013, r := 9 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (757 / 100) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 14), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 10), .pdd (29 / 2) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 11), .pdd (31 / 2) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 12), .pdd (33 / 2) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 13), .dmax { m := 944, r := 0, t := 1 }),
        ((4, 9), .pdd (137 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 10), .pdd (147 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 11), .pdd (313 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((5, 7), .pdd (273 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 8), .pdd (533 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 9), .pdd (533 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 10), .pdd (571 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 11), .pdd (609 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 6), .pdd (122) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 7), .pdd (114) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 8), .pdd (112) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 9), .pdd (112) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 10), .pdd (120) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 6), .pdd (222) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 7), .pdd (209) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 8), .pdd (204) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 9), .pdd (204) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 5), .pdd (468) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 6), .pdd (405) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 7), .pdd (381) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 8), .pdd (372) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 5), .pdd (939) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 6), .pdd (813) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 7), .pdd (765) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 4), .pdd (3000) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 5), .pdd (2100) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 6), .pdd (1820) { m := 986, r := 0, t := 1 } 493 0 0 1)
      ]
    },
    {
      lamPrev := 1002400000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 1 / 50, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200, 491 / 4000],
        ds := [1209 / 10000000, 3697 / 2500000, 21753 / 10000000, 5801 / 2000000, 19337 / 5000000, 25783 / 5000000, 13751 / 2000000, 45837 / 5000000, 15279 / 1250000, 162977 / 10000000],
        B' := 47307 / 100,
        cert := { m := 946, r := 7 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 944, r := 0, t := 1 }),
        ((2, 11), .pdd (111 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 12), .pdd (11) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 13), .pdd (11) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 14), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 9), .pdd (143 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 10), .pdd (138 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 11), .pdd (27) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 944, r := 0, t := 1 }),
        ((4, 8), .pdd (759 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 9), .pdd (333 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 10), .pdd (321 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 11), .pdd (629 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((5, 7), .pdd (203) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 8), .pdd (168) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 9), .pdd (147) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 10), .pdd (142) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 11), .dmax { m := 944, r := 0, t := 1 }),
        ((6, 6), .pdd (559) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 7), .pdd (420) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 8), .pdd (346) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 9), .pdd (304) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 10), .pdd (293) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 4), .pdd (12000) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 5), .pdd (5240) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 6), .pdd (3320) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 7), .pdd (2490) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 4), .pdd (18700) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 5), .pdd (8200) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((10, 6), .pdd (5190) { m := 986, r := 0, t := 1 } 493 0 0 1)
      ]
    },
    {
      lamPrev := 15011000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200, 491 / 4000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14501 / 5000000, 3867 / 1000000, 1289 / 250000, 68747 / 10000000, 91663 / 10000000, 61109 / 5000000, 81479 / 5000000],
        B' := 46467 / 100,
        cert := { m := 929, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (39 / 20) { m := 946, r := 0, t := 1 } 474 0 0 1),
        ((1, 14), .dmax { m := 944, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 944, r := 0, t := 1 }),
        ((2, 11), .pdd (231 / 50) { m := 946, r := 0, t := 1 } 474 0 0 1),
        ((2, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 944, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 944, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_m4_i0_r5_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_mid4_sixteen_W_P (some B_mid3_sixteen_W_P) caps_16_w8_1 chain_16_P_m4_i0_r5 = true := by
  decide +kernel

def chain_16_P_m4_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 375956480 / 1211,
  Dcell := 73429,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000],
    B' := 551,
    cert := { m := 1102, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 197750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 39 / 2000, 59 / 2000, 89 / 2000, 111 / 2000, 123 / 2000, 19 / 250, 17 / 200],
        ds := [27 / 500000, 2349 / 10000000, 6159 / 5000000, 9799 / 5000000, 26359 / 10000000, 17573 / 5000000, 23431 / 5000000, 62483 / 10000000, 83311 / 10000000],
        B' := 25459 / 50,
        cert := { m := 1018, r := 9 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (69 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 11), .pdd (56 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 12), .pdd (62 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 13), .dmax { m := 944, r := 0, t := 1 }),
        ((4, 9), .pdd (201 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 10), .pdd (229 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 11), .pdd (257 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((5, 8), .pdd (156 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 9), .pdd (181 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 10), .pdd (206 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 11), .pdd (231 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 7), .pdd (551 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 8), .pdd (651 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 9), .pdd (151 / 2) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 10), .pdd (86) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 6), .pdd (123) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 7), .pdd (135) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 8), .pdd (160) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 9), .pdd (186) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 6), .pdd (212) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 7), .pdd (234) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 8), .pdd (276) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 5), .pdd (409) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 6), .pdd (442) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 7), .pdd (487) { m := 986, r := 0, t := 1 } 493 0 0 1)
      ]
    },
    {
      lamPrev := 1061100000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 39 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200],
        ds := [999 / 10000000, 111 / 78125, 21861 / 10000000, 7287 / 2500000, 2429 / 625000, 51819 / 10000000, 69093 / 10000000, 23031 / 2500000, 122833 / 10000000],
        B' := 46657 / 100,
        cert := { m := 933, r := 7 / 50, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 944, r := 0, t := 1 }),
        ((2, 11), .pdd (551 / 50) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 12), .pdd (109 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 13), .pdd (109 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 14), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 9), .pdd (277 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 10), .pdd (134 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 11), .pdd (263 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 944, r := 0, t := 1 }),
        ((4, 8), .pdd (341 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 9), .pdd (323 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 10), .pdd (125 / 2) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 11), .pdd (613 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((5, 7), .pdd (166) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 8), .pdd (151) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 9), .pdd (143) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 10), .pdd (138) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 11), .dmax { m := 944, r := 0, t := 1 }),
        ((6, 6), .pdd (439) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 7), .pdd (341) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 8), .pdd (311) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 9), .pdd (294) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 10), .pdd (285) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 6), .pdd (845) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 7), .pdd (657) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 8), .pdd (598) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 9), .pdd (566) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 5), .pdd (2320) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 6), .pdd (1540) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 7), .pdd (1200) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 8), .pdd (1090) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 4), .pdd (8350) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 5), .pdd (3930) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 6), .pdd (2610) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((9, 7), .pdd (2030) { m := 986, r := 0, t := 1 } 493 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_m4_i0_r6_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_mid4_sixteen_W_P (some B_mid3_sixteen_W_P) caps_16_w8_1 chain_16_P_m4_i0_r6 = true := by
  decide +kernel

def chain_16_P_m4_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 2255738880 / 373,
  Dcell := 1101435,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000],
    B' := 53457 / 100,
    cert := { m := 1069, r := 7 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 19520000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 1 / 40, 73 / 2000, 49 / 1000, 59 / 1000, 303 / 4000, 17 / 200],
        ds := [27 / 500000, 1427 / 2500000, 4687 / 2500000, 1711 / 625000, 18251 / 5000000, 4867 / 1000000, 32447 / 5000000, 43263 / 5000000],
        B' := 11777 / 25,
        cert := { m := 942, r := 4 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (197 / 25) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 14), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 10), .pdd (73 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 11), .pdd (77 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 12), .pdd (163 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 13), .dmax { m := 944, r := 0, t := 1 }),
        ((4, 9), .pdd (303 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 10), .pdd (321 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 11), .pdd (34) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((5, 7), .pdd (276 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 8), .pdd (292 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 9), .pdd (621 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 10), .pdd (329 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 11), .dmax { m := 944, r := 0, t := 1 }),
        ((6, 7), .pdd (120) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 8), .pdd (127) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 9), .pdd (135) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 10), .pdd (143) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 6), .pdd (192) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 7), .pdd (201) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 8), .pdd (213) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 9), .pdd (226) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 5), .pdd (406) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 6), .pdd (404) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 7), .pdd (422) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((8, 8), .pdd (448) { m := 986, r := 0, t := 1 } 493 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_m4_i0_r7_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_mid4_sixteen_W_P (some B_mid3_sixteen_W_P) caps_16_w8_1 chain_16_P_m4_i0_r7 = true := by
  decide +kernel

def chain_16_P_m4_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 278151833600 / 1427,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000],
    B' := 12962 / 25,
    cert := { m := 1036, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1999500000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 1000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000],
        ds := [27 / 500000, 5509 / 5000000, 11301 / 5000000, 3767 / 1250000, 20091 / 5000000, 53577 / 10000000, 71437 / 10000000],
        B' := 45103 / 100,
        cert := { m := 902, r := 3 / 50, t := 2 }
      },
      closures := [
        ((2, 12), .pdd (51 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 13), .pdd (103 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 14), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 9), .pdd (111 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 10), .pdd (219 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 11), .pdd (219 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 12), .pdd (22) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 13), .dmax { m := 944, r := 0, t := 1 }),
        ((4, 8), .pdd (53) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 9), .pdd (258 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 10), .pdd (511 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 11), .pdd (51) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((5, 7), .pdd (124) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 8), .pdd (117) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 9), .pdd (114) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 10), .pdd (113) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 11), .dmax { m := 944, r := 0, t := 1 }),
        ((6, 6), .pdd (283) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 7), .pdd (255) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 8), .pdd (242) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 9), .pdd (235) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 10), .pdd (233) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 6), .pdd (544) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 7), .pdd (491) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 8), .pdd (465) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((7, 9), .pdd (453) { m := 986, r := 0, t := 1 } 493 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_m4_i0_r8_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_mid4_sixteen_W_P (some B_mid3_sixteen_W_P) caps_16_w8_1 chain_16_P_m4_i0_r8 = true := by
  decide +kernel

def chain_16_P_m4_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 787320000000000 / 2171,
  Dcell := 38443359375,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000],
    B' := 53129 / 100,
    cert := { m := 1062, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 7538000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 13 / 1000, 29 / 1000, 41 / 1000, 103 / 2000, 63 / 1000],
        ds := [27 / 500000, 3109 / 5000000, 2931 / 1250000, 6253 / 2000000, 41687 / 10000000, 55583 / 10000000],
        B' := 47513 / 100,
        cert := { m := 950, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (891 / 100) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 13), .pdd (231 / 25) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((2, 14), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 10), .pdd (159 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 11), .pdd (82 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 12), .pdd (17) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((3, 13), .dmax { m := 944, r := 0, t := 1 }),
        ((4, 8), .pdd (164 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 9), .pdd (337 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 10), .pdd (174 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 11), .pdd (36) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((4, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((5, 7), .pdd (357 / 5) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 8), .pdd (145 / 2) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 9), .pdd (149 / 2) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 10), .pdd (769 / 10) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((5, 11), .dmax { m := 944, r := 0, t := 1 }),
        ((6, 6), .pdd (149) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 7), .pdd (147) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 8), .pdd (150) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 9), .pdd (154) { m := 986, r := 0, t := 1 } 493 0 0 1),
        ((6, 10), .pdd (159) { m := 986, r := 0, t := 1 } 493 0 0 1)
      ]
    },
    {
      lamPrev := 6740200000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6583 / 1250000],
        B' := 11386 / 25,
        cert := { m := 910, r := 22 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (263 / 100) { m := 950, r := 0, t := 1 } 476 0 0 1),
        ((1, 14), .dmax { m := 944, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 944, r := 0, t := 1 }),
        ((2, 11), .pdd (33 / 5) { m := 950, r := 0, t := 1 } 476 0 0 1),
        ((2, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 944, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 9), .pdd (15) { m := 950, r := 0, t := 1 } 476 0 0 1),
        ((3, 10), .pdd (157 / 10) { m := 950, r := 0, t := 1 } 476 0 0 1),
        ((3, 11), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 944, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 944, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_m4_i0_r9_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_mid4_sixteen_W_P (some B_mid3_sixteen_W_P) caps_16_w8_1 chain_16_P_m4_i0_r9 = true := by
  decide +kernel

private def Wlo_16_P_m4 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_16_P_m4 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 8

private def capsOf_16_P_m4 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_16_w8_1

private def chainOf_16_P_m4 (iv : Fin 1) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_16_P_m4_i0_r4
  | _, 1 => chain_16_P_m4_i0_r5
  | _, 2 => chain_16_P_m4_i0_r6
  | _, 3 => chain_16_P_m4_i0_r7
  | _, 4 => chain_16_P_m4_i0_r8
  | _, _ => chain_16_P_m4_i0_r9

private def ivList_16_P_m4 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_sixteen_W_P_m4
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_sixteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 16 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid4_sixteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_sixteen_W_P primes_sixteen_W_P
    460 0 0 1 modulus_sixteen_W_P primes_sixteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_sixteen_W_P.toFinset, q) = NQ_sixteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_sixteen_W_P_eq.symm)
  have hdvd : 12252240 * NQ_sixteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_16_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 16) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_sixteen_W_P) (Q := primes_sixteen_W_P.toFinset) (facs := facsBase16)
    (tab := GcdShiftGen.dmaxTable 16) (Mn := StagedCells.sharpM_16)
    (B_mid := B_mid4_sixteen_W_P) (B_prior := (some B_mid3_sixteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_16_ok hdvd GcdShiftGen.checkDmaxTable_16_ok sharpM_16_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_sixteen_W_P_m3 hprev hprime_divs v hv hprim)
    ivList_16_P_m4 Wlo_16_P_m4 Whi_16_P_m4 capsOf_16_P_m4 (fun _ => Fin 6) chainOf_16_P_m4
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_16_P_m4], by norm_num [Wlo_16_P_m4]; linarith, by norm_num [Whi_16_P_m4]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 16 := by
      have h := LonelyRunner.rieszDelta_sixteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 16) (r_hi := 9) (by omega) hδ
      scCap16 38443359375 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap16 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap16 r a ≤ (chainOf_16_P_m4 iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap16 4 a ≤ 283 := scCap16_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap16 5 a ≤ 4240 := scCap16_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap16 6 a ≤ 73429 := scCap16_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap16 7 a ≤ 1101435 := scCap16_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap16 8 a ≤ 27163265 := scCap16_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap16 9 a ≤ 38443359375 := scCap16_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_16_P_m4 iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 16) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_16_P_m4 iv ⟨5, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_16_P_m4 iv ⟨5, by omega⟩).Dcell = 38443359375 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_16_P_m4 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_16_P_m4_i0_r4 from rfl]; dsimp only [chain_16_P_m4_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2009 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P_m4 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_16_P_m4_i0_r5 from rfl]; dsimp only [chain_16_P_m4_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (3127 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P_m4 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_16_P_m4_i0_r6 from rfl]; dsimp only [chain_16_P_m4_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1211 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P_m4 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_16_P_m4_i0_r7 from rfl]; dsimp only [chain_16_P_m4_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (373 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P_m4 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_16_P_m4_i0_r8 from rfl]; dsimp only [chain_16_P_m4_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (1427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P_m4 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_16_P_m4_i0_r9 from rfl]; dsimp only [chain_16_P_m4_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (2171 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w8_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_16_P_m4, caps_16_w8_1] using hRle) (by simpa [capsOf_16_P_m4, caps_16_w8_1] using hcap_ne) s hs
      simpa [Whi_16_P_m4] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_16_P_m4_i0_r4_ok
      · exact chain_16_P_m4_i0_r5_ok
      · exact chain_16_P_m4_i0_r6_ok
      · exact chain_16_P_m4_i0_r7_ok
      · exact chain_16_P_m4_i0_r8_ok
      · exact chain_16_P_m4_i0_r9_ok

def caps_16_w25_16_pairs : List (ℕ × ℕ) :=
  [(41, 4000), (41, 2000), (123, 4000), (21, 500), (109, 2000), (17, 250), (33, 400), (79, 800), (467, 4000), (549, 4000), (161, 1000), (379, 2000), (901, 4000), (547, 2000), (0, 1)]
def caps_16_w25_16 : List ℚ := ratCapsToList caps_16_w25_16_pairs
theorem caps_16_w25_16_ok : checkRatCapsNatDyadic 16 2048 25 16 caps_16_w25_16_pairs = true := by
  decide +kernel

def chain_16_P_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 1448960 / 2009,
  Dcell := 283,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000],
    B' := 28539 / 50,
    cert := { m := 1141, r := 14 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 3888000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 29 / 2000, 1 / 40, 73 / 2000, 93 / 2000, 59 / 1000, 143 / 2000, 19 / 250, 37 / 400, 11 / 102],
        ds := [27 / 500000, 1919 / 10000000, 1487 / 2500000, 3213 / 2000000, 1071 / 500000, 357 / 125000, 38081 / 10000000, 2031 / 400000, 67701 / 10000000, 50173 / 5000000, 26759 / 2000000],
        B' := 13733 / 25,
        cert := { m := 1098, r := 16 / 25, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (27 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (91 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (41 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (121 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (101 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (61 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (59 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (227 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (437 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (461 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (109 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (529 / 250) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (701 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 265830000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 1 / 50, 33 / 1000, 93 / 2000, 59 / 1000, 19 / 250, 19 / 250, 199 / 2000, 199 / 2000, 117 / 1000],
        ds := [27 / 500000, 2349 / 10000000, 3277 / 2500000, 1951 / 1000000, 13007 / 5000000, 17343 / 5000000, 5781 / 1250000, 1927 / 312500, 82219 / 10000000, 54813 / 5000000, 75767 / 5000000],
        B' := 10607 / 20,
        cert := { m := 1060, r := 7 / 10, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (137 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (181 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (73 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (531 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (223 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (15 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (113 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (196 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (371 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (156 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (939 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (543 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (54 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (181 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (69 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (137 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (184 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (19) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (137 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (111 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 24822000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 21 / 500, 109 / 2000, 17 / 250, 33 / 400, 79 / 800, 43 / 400, 27 / 200, 27 / 200],
        ds := [27 / 500000, 1427 / 2500000, 9777 / 5000000, 26073 / 10000000, 8691 / 2500000, 46353 / 10000000, 12361 / 2000000, 82407 / 10000000, 27469 / 2500000, 73251 / 5000000, 24417 / 1250000],
        B' := 20071 / 40,
        cert := { m := 1003, r := 11 / 20, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (69 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (159 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (109 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (141 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (89 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (9 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (221 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (329 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (113 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (583 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (184 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (253 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (107 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (639 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (219 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (113 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (56 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (463 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (196 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (117 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (161 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (191 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (789 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (67 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (791 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (163 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (277 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (329 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (191 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (197 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (83 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (24) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 697850000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 21 / 500, 109 / 2000, 17 / 250, 33 / 400, 79 / 800, 467 / 4000, 549 / 4000, 161 / 1000],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 16367 / 5000000, 9649 / 2000000, 65753 / 10000000, 87671 / 10000000, 7311 / 625000, 2437 / 156250, 208259 / 10000000, 283309 / 10000000],
        B' := 93057 / 200,
        cert := { m := 930, r := 57 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (5 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (79 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (107 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (147 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (17 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (98 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (23 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((9, 4), .pdd (128 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (451 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (667 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (891 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 3), .pdd (127 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (379 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (333 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (493 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 3), .pdd (171 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (513 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (451 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 7288700000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 21 / 500, 109 / 2000, 17 / 250, 33 / 400, 79 / 800, 467 / 4000, 549 / 4000, 161 / 1000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 16367 / 5000000, 9649 / 2000000, 65753 / 10000000, 87671 / 10000000, 7311 / 625000, 2437 / 156250, 208259 / 10000000, 283309 / 10000000],
        B' := 22851 / 50,
        cert := { m := 914, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 13), .pdd (61 / 50) { m := 930, r := 0, t := 1 } 466 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i0_r4_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w25_16 chain_16_P_i0_r4 = true := by
  decide +kernel

def chain_16_P_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 819200 / 59,
  Dcell := 4240,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
    B' := 28121 / 50,
    cert := { m := 1124, r := 21 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1064400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 17 / 1000, 29 / 1000, 73 / 2000, 19 / 400, 59 / 1000, 19 / 250, 77 / 1000, 199 / 2000],
        ds := [27 / 500000, 1919 / 10000000, 4549 / 5000000, 8139 / 5000000, 4341 / 2000000, 28941 / 10000000, 38589 / 10000000, 51453 / 10000000, 17151 / 2500000, 79417 / 5000000],
        B' := 106151 / 200,
        cert := { m := 1061, r := 51 / 100, t := 6 }
      },
      closures := [
        ((3, 12), .pdd (153 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (201 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (227 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (311 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (247 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (97 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (141 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (31 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (126 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (793 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (33 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (609 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (99 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (103 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (19 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (213 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (653 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (147 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (131 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (401 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 20329000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 1 / 25, 109 / 2000, 17 / 250, 159 / 2000, 79 / 800, 203 / 2000, 27 / 200],
        ds := [27 / 500000, 1427 / 2500000, 5209 / 2500000, 13891 / 5000000, 37043 / 10000000, 49391 / 10000000, 13171 / 2000000, 87807 / 10000000, 117077 / 10000000, 158439 / 5000000],
        B' := 19369 / 40,
        cert := { m := 968, r := 9 / 20, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (29 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (173 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (233 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (217 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (199 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (419 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (291 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (383 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (56 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (193 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (146 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (407 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (113 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (53 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (449 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (387 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (117 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (163 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (33 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (699 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (91 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (41 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (87 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (299 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (11 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (413 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (35 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 60545000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 21 / 500, 109 / 2000, 17 / 250, 33 / 400, 79 / 800, 467 / 4000, 549 / 4000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 16367 / 5000000, 9649 / 2000000, 65753 / 10000000, 87671 / 10000000, 7311 / 625000, 2437 / 156250, 208259 / 10000000],
        B' := 45217 / 100,
        cert := { m := 904, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (33 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 14), .pdd (29 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (73 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (163 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (549 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (637 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (361 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (111 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (62 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (143 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((7, 5), .pdd (503 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (619 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (362 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (819 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (911 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (103) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (137) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (169) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (197) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 3), .pdd (404 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (152) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (202) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (249) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i0_r5_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w25_16 chain_16_P_i0_r5 = true := by
  decide +kernel

def chain_16_P_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 375956480 / 1211,
  Dcell := 73429,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000],
    B' := 551,
    cert := { m := 1102, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 197750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 21 / 1000, 63 / 2000, 93 / 2000, 59 / 1000, 17 / 250, 19 / 250, 191 / 2000],
        ds := [27 / 500000, 2349 / 10000000, 3687 / 2500000, 22047 / 10000000, 29519 / 10000000, 39359 / 10000000, 52479 / 10000000, 17493 / 2500000, 33439 / 2500000],
        B' := 99877 / 200,
        cert := { m := 998, r := 77 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (147 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (307 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (407 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (41 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (269 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (201 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (28 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (87 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (533 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (199 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (19 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (71 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (58 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (203 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (157 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (587 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 311990000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 21 / 500, 109 / 2000, 17 / 250, 33 / 400, 79 / 800, 467 / 4000],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 16367 / 5000000, 9649 / 2000000, 65753 / 10000000, 87671 / 10000000, 7311 / 625000, 2437 / 156250],
        B' := 11358 / 25,
        cert := { m := 908, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (5 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (199 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (47 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (23 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (733 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (179 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (53 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (44 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (119 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (76 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (37 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (127 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (171 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (231 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (147 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (36) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (31 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (233 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (313 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (423 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (54) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (53 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (198 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (533 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (721 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (237 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (423 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (633 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (426 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i0_r6_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w25_16 chain_16_P_i0_r6 = true := by
  decide +kernel

def chain_16_P_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 2255738880 / 373,
  Dcell := 1101435,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000],
    B' := 106913 / 200,
    cert := { m := 1069, r := 13 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 19520000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 27 / 1000, 3 / 80, 27 / 500, 8 / 125, 19 / 250, 97 / 1000],
        ds := [27 / 500000, 1427 / 2500000, 10713 / 5000000, 3571 / 1250000, 42511 / 10000000, 28341 / 5000000, 75577 / 10000000, 29061 / 2000000],
        B' := 92373 / 200,
        cert := { m := 923, r := 73 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (36 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (43 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (47 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (72 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (117 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (163 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (429 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (167 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (14 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (21 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (146 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (769 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (607 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (911 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (127 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (73 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (179 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (12) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (18) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (213 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (267 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (21 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (88 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 2206200000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 21 / 500, 109 / 2000, 17 / 250, 33 / 400, 79 / 800],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 16367 / 5000000, 9649 / 2000000, 65753 / 10000000, 87671 / 10000000, 589 / 50000],
        B' := 43647 / 100,
        cert := { m := 872, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (29 / 25) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (249 / 100) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (443 / 100) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((3, 10), .pdd (53 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (401 / 50) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((4, 9), .pdd (499 / 50) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((4, 10), .pdd (119 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (25 / 2) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((5, 8), .pdd (83 / 5) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((5, 9), .pdd (207 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((5, 10), .pdd (247 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (84 / 5) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((6, 7), .pdd (243 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((6, 8), .pdd (161 / 5) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((6, 9), .pdd (401 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((6, 10), .pdd (479 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((7, 5), .pdd (91 / 5) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((7, 6), .pdd (307 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((7, 7), .pdd (223 / 5) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((7, 8), .pdd (59) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((7, 9), .pdd (147 / 2) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((8, 5), .pdd (311 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((8, 6), .pdd (262 / 5) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((8, 7), .pdd (76) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((8, 8), .pdd (101) { m := 923, r := 0, t := 1 } 462 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i0_r7_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w25_16 chain_16_P_i0_r7 = true := by
  decide +kernel

def chain_16_P_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 278151833600 / 1427,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000],
    B' := 12962 / 25,
    cert := { m := 1036, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1999500000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 1000, 123 / 4000, 21 / 500, 109 / 2000, 17 / 250, 33 / 400],
        ds := [27 / 500000, 5509 / 5000000, 12641 / 5000000, 3371 / 1000000, 9649 / 2000000, 65753 / 10000000, 87671 / 10000000],
        B' := 889 / 2,
        cert := { m := 889, r := 0, t := 1 }
      },
      closures := [
        ((2, 12), .pdd (159 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (287 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (69 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (291 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (519 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (323 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (403 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (301 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (829 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (54 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (231 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (781 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (117 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (161 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (209 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (103 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (423 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (143 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (107 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (59 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i0_r8_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w25_16 chain_16_P_i0_r8 = true := by
  decide +kernel

def chain_16_P_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 787320000000000 / 2171,
  Dcell := 38443359375,
  W_lo := 1 / 2,
  W_hi := 25 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000],
    B' := 106257 / 200,
    cert := { m := 1062, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 7538000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 7 / 500, 29 / 1000, 21 / 500, 109 / 2000, 17 / 250],
        ds := [27 / 500000, 3649 / 5000000, 25797 / 10000000, 36497 / 10000000, 48663 / 10000000, 66143 / 10000000],
        B' := 93843 / 200,
        cert := { m := 938, r := 43 / 100, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (133 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (8 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (167 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (9 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (261 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (177 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (114 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (233 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (373 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (541 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (733 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (943 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (61 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (113 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (723 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (21 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (71 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 3219000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 21 / 500, 109 / 2000, 17 / 250],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 16367 / 5000000, 9649 / 2000000, 66143 / 10000000],
        B' := 45101 / 100,
        cert := { m := 902, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 13), .pdd (191 / 100) { m := 938, r := 0, t := 1 } 470 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (449 / 100) { m := 938, r := 0, t := 1 } 470 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (927 / 100) { m := 938, r := 0, t := 1 } 470 0 0 1),
        ((3, 10), .pdd (51 / 5) { m := 938, r := 0, t := 1 } 470 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i0_r9_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w25_16 chain_16_P_i0_r9 = true := by
  decide +kernel

def caps_16_w31_16_pairs : List (ℕ × ℕ) :=
  [(41, 4000), (41, 2000), (123, 4000), (83, 2000), (43, 800), (67, 1000), (13, 160), (97, 1000), (459, 4000), (539, 4000), (633, 4000), (93, 500), (177, 800), (43, 160), (0, 1)]
def caps_16_w31_16 : List ℚ := ratCapsToList caps_16_w31_16_pairs
theorem caps_16_w31_16_ok : checkRatCapsNatDyadic 16 2048 31 16 caps_16_w31_16_pairs = true := by
  decide +kernel

def chain_16_P_i1_r4 : WIntervalChainRat := {
  r := 4,
  X := 28979200 / 40629,
  Dcell := 283,
  W_lo := 25 / 16,
  W_hi := 31 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000],
    B' := 57069 / 100,
    cert := { m := 1141, r := 19 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 3888000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 29 / 2000, 1 / 40, 73 / 2000, 93 / 2000, 59 / 1000, 143 / 2000, 19 / 250, 37 / 400, 11 / 102],
        ds := [27 / 500000, 1919 / 10000000, 1487 / 2500000, 3213 / 2000000, 1071 / 500000, 357 / 125000, 38081 / 10000000, 2031 / 400000, 67701 / 10000000, 50173 / 5000000, 26759 / 2000000],
        B' := 54923 / 100,
        cert := { m := 1098, r := 23 / 50, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (27 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (91 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (41 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (121 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (101 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (61 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (59 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (227 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (437 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (461 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (109 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (529 / 250) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (701 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 265830000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 1 / 50, 33 / 1000, 93 / 2000, 59 / 1000, 19 / 250, 19 / 250, 199 / 2000, 199 / 2000, 117 / 1000],
        ds := [27 / 500000, 2349 / 10000000, 3277 / 2500000, 1951 / 1000000, 13007 / 5000000, 17343 / 5000000, 5781 / 1250000, 1927 / 312500, 82219 / 10000000, 54813 / 5000000, 75767 / 5000000],
        B' := 26513 / 50,
        cert := { m := 1060, r := 13 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (137 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (181 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (73 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (531 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (223 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (15 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (113 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (196 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (371 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (156 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (939 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (543 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (54 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (181 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (69 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (137 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (184 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (19) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (137 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (111 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 24822000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 83 / 2000, 43 / 800, 67 / 1000, 13 / 160, 97 / 1000, 43 / 400, 539 / 4000, 27 / 200],
        ds := [27 / 500000, 1427 / 2500000, 9777 / 5000000, 26073 / 10000000, 8691 / 2500000, 46353 / 10000000, 12361 / 2000000, 82407 / 10000000, 27469 / 2500000, 73251 / 5000000, 24417 / 1250000],
        B' := 50169 / 100,
        cert := { m := 1003, r := 19 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (69 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (81 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (111 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (181 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (229 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (113 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (337 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (463 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (597 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (377 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (261 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (441 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (659 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (226 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (117 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (58 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (24 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (407 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (61 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (167 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (401 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (829 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (141 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (21) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (791 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (163 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (277 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (83 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (961 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (199 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (83 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (24) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 697850000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 83 / 2000, 43 / 800, 67 / 1000, 13 / 160, 97 / 1000, 459 / 4000, 539 / 4000, 633 / 4000],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 3883 / 1250000, 46667 / 10000000, 12667 / 2000000, 84447 / 10000000, 28149 / 2500000, 9383 / 625000, 200171 / 10000000, 4303 / 156250],
        B' := 93527 / 200,
        cert := { m := 935, r := 27 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (5 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (79 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (107 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (147 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (17 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (98 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (23 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((9, 4), .pdd (271 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (238 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (141 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (941 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 3), .pdd (183 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (274 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (963 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 9886300000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 83 / 2000, 43 / 800, 67 / 1000, 13 / 160, 97 / 1000, 459 / 4000, 539 / 4000, 633 / 4000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 3883 / 1250000, 46667 / 10000000, 12667 / 2000000, 84447 / 10000000, 28149 / 2500000, 9383 / 625000, 200171 / 10000000, 4303 / 156250],
        B' := 45937 / 100,
        cert := { m := 918, r := 37 / 50, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (139 / 100) { m := 935, r := 0, t := 1 } 468 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i1_r4_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w31_16 chain_16_P_i1_r4 = true := by
  decide +kernel

def chain_16_P_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 819200 / 59,
  Dcell := 4240,
  W_lo := 25 / 16,
  W_hi := 31 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
    B' := 28121 / 50,
    cert := { m := 1124, r := 21 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1064400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 17 / 1000, 29 / 1000, 73 / 2000, 19 / 400, 59 / 1000, 19 / 250, 77 / 1000, 199 / 2000],
        ds := [27 / 500000, 1919 / 10000000, 4549 / 5000000, 8139 / 5000000, 4341 / 2000000, 28941 / 10000000, 38589 / 10000000, 51453 / 10000000, 17151 / 2500000, 79417 / 5000000],
        B' := 106151 / 200,
        cert := { m := 1061, r := 51 / 100, t := 6 }
      },
      closures := [
        ((3, 12), .pdd (153 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (201 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (227 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (311 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (247 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (97 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (141 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (31 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (126 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (793 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (33 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (609 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (99 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (103 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (19 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (213 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (653 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (147 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (131 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (401 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 20329000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 1 / 25, 43 / 800, 67 / 1000, 159 / 2000, 97 / 1000, 203 / 2000, 539 / 4000],
        ds := [27 / 500000, 1427 / 2500000, 5209 / 2500000, 13891 / 5000000, 37043 / 10000000, 49391 / 10000000, 13171 / 2000000, 87807 / 10000000, 117077 / 10000000, 314181 / 10000000],
        B' := 96859 / 200,
        cert := { m := 968, r := 59 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (29 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (173 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (233 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (217 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (51 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (77 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (43 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (597 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (157 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (199 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (301 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (839 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (117 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (53 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (449 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (387 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (117 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (163 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (347 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (147 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (127 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (96 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (41 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (87 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (299 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (277 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (831 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (88 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 61065000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 83 / 2000, 43 / 800, 67 / 1000, 13 / 160, 97 / 1000, 459 / 4000, 539 / 4000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 3883 / 1250000, 46667 / 10000000, 12667 / 2000000, 84447 / 10000000, 28149 / 2500000, 9383 / 625000, 200171 / 10000000],
        B' := 90877 / 200,
        cert := { m := 908, r := 77 / 100, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (33 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 14), .pdd (36 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (291 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (137 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (127 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (36 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (113 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (25 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (29 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((7, 5), .pdd (52) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (64) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (749 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (424 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (943 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (108) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (144) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (177) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (208) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i1_r5_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w31_16 chain_16_P_i1_r5 = true := by
  decide +kernel

def chain_16_P_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 375956480 / 1211,
  Dcell := 73429,
  W_lo := 25 / 16,
  W_hi := 31 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000],
    B' := 551,
    cert := { m := 1102, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 197750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 21 / 1000, 63 / 2000, 93 / 2000, 59 / 1000, 17 / 250, 19 / 250, 191 / 2000],
        ds := [27 / 500000, 2349 / 10000000, 3687 / 2500000, 22047 / 10000000, 29519 / 10000000, 39359 / 10000000, 52479 / 10000000, 17493 / 2500000, 33439 / 2500000],
        B' := 99877 / 200,
        cert := { m := 998, r := 77 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (147 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (307 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (407 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (41 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (269 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (201 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (28 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (87 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (533 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (199 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (19 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (71 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (58 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (203 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (157 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (587 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 311990000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 83 / 2000, 43 / 800, 67 / 1000, 13 / 160, 97 / 1000, 459 / 4000],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 3883 / 1250000, 46667 / 10000000, 31713 / 5000000, 10571 / 1250000, 56379 / 5000000, 18793 / 1250000],
        B' := 45617 / 100,
        cert := { m := 912, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (5 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (199 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (47 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (146 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (149 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (91 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (54 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (451 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (61 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (31 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (19) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (131 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (88 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (119 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (152 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (371 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (161 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (241 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (65 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (439 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (56) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (279 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (417 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (561 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (379 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (447 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (669 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (90) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i1_r6_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w31_16 chain_16_P_i1_r6 = true := by
  decide +kernel

def chain_16_P_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 2255738880 / 373,
  Dcell := 1101435,
  W_lo := 25 / 16,
  W_hi := 31 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000],
    B' := 106913 / 200,
    cert := { m := 1069, r := 13 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 19520000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 27 / 1000, 3 / 80, 43 / 800, 8 / 125, 19 / 250, 97 / 1000],
        ds := [27 / 500000, 1427 / 2500000, 10713 / 5000000, 3571 / 1250000, 42511 / 10000000, 28341 / 5000000, 75577 / 10000000, 29061 / 2000000],
        B' := 92373 / 200,
        cert := { m := 923, r := 73 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (36 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (43 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (47 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (72 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (117 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (163 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (429 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (169 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (141 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (106 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (589 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (31 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (607 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (911 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (127 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (73 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (179 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (12) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (18) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (213 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (267 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (21 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (88 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 2206200000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 83 / 2000, 43 / 800, 67 / 1000, 13 / 160, 97 / 1000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 3883 / 1250000, 46667 / 10000000, 6343 / 1000000, 42287 / 5000000, 56383 / 5000000],
        B' := 10952 / 25,
        cert := { m := 876, r := 4 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (29 / 25) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (249 / 100) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (443 / 100) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((3, 10), .pdd (53 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (163 / 20) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((4, 9), .pdd (51 / 5) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((4, 10), .pdd (121 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (173 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((6, 7), .pdd (251 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((6, 8), .pdd (166 / 5) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((6, 9), .pdd (207 / 5) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((6, 10), .pdd (247 / 5) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((7, 5), .pdd (189 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((7, 6), .pdd (319 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((7, 7), .pdd (463 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((7, 8), .pdd (613 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1),
        ((7, 9), .pdd (763 / 10) { m := 923, r := 0, t := 1 } 462 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i1_r7_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w31_16 chain_16_P_i1_r7 = true := by
  decide +kernel

def chain_16_P_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 278151833600 / 1427,
  Dcell := 27163265,
  W_lo := 25 / 16,
  W_hi := 31 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000],
    B' := 12962 / 25,
    cert := { m := 1036, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1999500000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 1000, 123 / 4000, 83 / 2000, 43 / 800, 67 / 1000, 13 / 160],
        ds := [27 / 500000, 5509 / 5000000, 24567 / 10000000, 8189 / 2500000, 46667 / 10000000, 15909 / 2500000, 5303 / 625000],
        B' := 89149 / 200,
        cert := { m := 891, r := 49 / 100, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (159 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (287 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (69 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (74 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (407 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (132 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (657 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (413 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (617 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (849 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (11) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (119 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (403 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (83 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (43 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (427 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (879 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (149 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (111 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (153 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i1_r8_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w31_16 chain_16_P_i1_r8 = true := by
  decide +kernel

def chain_16_P_i1_r9 : WIntervalChainRat := {
  r := 9,
  X := 787320000000000 / 2171,
  Dcell := 38443359375,
  W_lo := 25 / 16,
  W_hi := 31 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000],
    B' := 106257 / 200,
    cert := { m := 1062, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 7538000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 7 / 500, 29 / 1000, 83 / 2000, 43 / 800, 67 / 1000],
        ds := [27 / 500000, 3649 / 5000000, 25797 / 10000000, 17553 / 5000000, 5851 / 1250000, 63991 / 10000000],
        B' := 4701 / 10,
        cert := { m := 940, r := 1 / 5, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (133 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (8 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (167 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (183 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (133 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (18 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (463 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (119 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (191 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (277 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (751 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (483 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (251 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (233 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (373 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (54 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (147 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 3596200000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 83 / 2000, 43 / 800, 67 / 1000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 3883 / 1250000, 46667 / 10000000, 63991 / 10000000],
        B' := 11299 / 25,
        cert := { m := 903, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (2) { m := 940, r := 0, t := 1 } 471 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (119 / 25) { m := 940, r := 0, t := 1 } 471 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (249 / 25) { m := 940, r := 0, t := 1 } 471 0 0 1),
        ((3, 10), .pdd (109 / 10) { m := 940, r := 0, t := 1 } 471 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i1_r9_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w31_16 chain_16_P_i1_r9 = true := by
  decide +kernel

def caps_16_w17_8_pairs : List (ℕ × ℕ) :=
  [(41, 4000), (41, 2000), (123, 4000), (33, 800), (213, 4000), (133, 2000), (323, 4000), (77, 800), (57, 500), (107, 800), (157, 1000), (369, 2000), (439, 2000), (1067, 4000), (0, 1)]
def caps_16_w17_8 : List ℚ := ratCapsToList caps_16_w17_8_pairs
theorem caps_16_w17_8_ok : checkRatCapsNatDyadic 16 2048 17 8 caps_16_w17_8_pairs = true := by
  decide +kernel

def chain_16_P_i2_r4 : WIntervalChainRat := {
  r := 4,
  X := 5795840 / 10271,
  Dcell := 283,
  W_lo := 31 / 16,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000],
    B' := 113763 / 200,
    cert := { m := 1137, r := 63 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 3888000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 29 / 2000, 1 / 40, 73 / 2000, 93 / 2000, 59 / 1000, 143 / 2000, 19 / 250, 37 / 400, 11 / 102],
        ds := [27 / 500000, 1919 / 10000000, 1487 / 2500000, 3213 / 2000000, 1071 / 500000, 357 / 125000, 38081 / 10000000, 2031 / 400000, 67701 / 10000000, 50173 / 5000000, 26759 / 2000000],
        B' := 109471 / 200,
        cert := { m := 1094, r := 71 / 100, t := 6 }
      },
      closures := [
        ((3, 12), .pdd (27 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (91 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (41 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (121 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (101 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (61 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (59 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (227 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (437 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (461 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (109 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (529 / 250) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (701 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 265830000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 1 / 50, 33 / 1000, 93 / 2000, 59 / 1000, 19 / 250, 19 / 250, 199 / 2000, 199 / 2000, 117 / 1000],
        ds := [27 / 500000, 2349 / 10000000, 3277 / 2500000, 1951 / 1000000, 13007 / 5000000, 17343 / 5000000, 5781 / 1250000, 1927 / 312500, 82219 / 10000000, 54813 / 5000000, 75767 / 5000000],
        B' := 105677 / 200,
        cert := { m := 1056, r := 77 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (137 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (181 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (73 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (531 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (223 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (15 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (113 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (196 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (371 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (156 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (939 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (543 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (54 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (181 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (69 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (137 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (184 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (19) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (137 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (111 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 24822000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 33 / 800, 213 / 4000, 133 / 2000, 323 / 4000, 77 / 800, 43 / 400, 107 / 800, 27 / 200],
        ds := [27 / 500000, 1427 / 2500000, 9777 / 5000000, 26073 / 10000000, 8691 / 2500000, 46353 / 10000000, 12361 / 2000000, 82407 / 10000000, 27469 / 2500000, 73251 / 5000000, 24417 / 1250000],
        B' := 99963 / 200,
        cert := { m := 999, r := 63 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (69 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (163 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (56 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (289 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (73 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (231 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (343 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (47 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (607 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (383 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (53 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (112 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (67 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (459 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (119 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (59 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (122 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (827 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (123 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (169 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (41 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (212 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (72 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (43 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (791 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (163 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (277 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (17 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (493 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (102 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (83 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (24) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 697850000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 33 / 800, 213 / 4000, 133 / 2000, 323 / 4000, 77 / 800, 57 / 500, 107 / 800, 157 / 1000],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 7559 / 2500000, 9071 / 2000000, 31221 / 5000000, 83257 / 10000000, 11101 / 1000000, 74007 / 5000000, 24669 / 1250000, 27037 / 1000000],
        B' := 11673 / 25,
        cert := { m := 933, r := 21 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (5 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (79 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (107 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (147 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (17 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (98 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (23 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((9, 4), .pdd (138 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (243 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (719 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (961 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 3), .pdd (189 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (113 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (993 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 11428000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 33 / 800, 213 / 4000, 133 / 2000, 323 / 4000, 77 / 800, 57 / 500, 107 / 800, 157 / 1000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 7559 / 2500000, 9071 / 2000000, 31221 / 5000000, 83257 / 10000000, 11101 / 1000000, 74007 / 5000000, 24669 / 1250000, 27037 / 1000000],
        B' := 91731 / 200,
        cert := { m := 917, r := 31 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (127 / 100) { m := 933, r := 0, t := 1 } 467 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i2_r4_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w17_8 chain_16_P_i2_r4 = true := by
  decide +kernel

def chain_16_P_i2_r5 : WIntervalChainRat := {
  r := 5,
  X := 434176000 / 32501,
  Dcell := 4240,
  W_lo := 31 / 16,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
    B' := 112423 / 200,
    cert := { m := 1124, r := 23 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1064400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 17 / 1000, 29 / 1000, 73 / 2000, 19 / 400, 59 / 1000, 19 / 250, 77 / 1000, 199 / 2000],
        ds := [27 / 500000, 1919 / 10000000, 4549 / 5000000, 8139 / 5000000, 4341 / 2000000, 28941 / 10000000, 38589 / 10000000, 51453 / 10000000, 17151 / 2500000, 79417 / 5000000],
        B' := 10609 / 20,
        cert := { m := 1060, r := 9 / 10, t := 6 }
      },
      closures := [
        ((3, 12), .pdd (153 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (201 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (227 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (311 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (247 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (97 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (141 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (31 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (126 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (793 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (33 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (609 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (99 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (103 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (19 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (213 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (653 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (147 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (131 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (401 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 20329000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 1 / 25, 213 / 4000, 133 / 2000, 159 / 2000, 77 / 800, 203 / 2000, 107 / 800],
        ds := [27 / 500000, 1427 / 2500000, 5209 / 2500000, 13891 / 5000000, 37043 / 10000000, 49391 / 10000000, 13171 / 2000000, 87807 / 10000000, 117077 / 10000000, 151721 / 5000000],
        B' := 96853 / 200,
        cert := { m := 968, r := 53 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (29 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (173 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (233 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (217 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (207 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (313 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (437 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (607 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (399 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (47 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (101 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (153 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (853 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (59 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (53 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (449 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (387 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (117 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (163 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (71 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (751 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (13) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (98 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (41 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (87 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (299 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (71 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (853 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (181 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 63226000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 33 / 800, 213 / 4000, 133 / 2000, 323 / 4000, 77 / 800, 57 / 500, 107 / 800],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 7559 / 2500000, 9071 / 2000000, 31221 / 5000000, 83257 / 10000000, 11101 / 1000000, 74007 / 5000000, 24669 / 1250000],
        B' := 91017 / 200,
        cert := { m := 910, r := 17 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (131 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 14), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (289 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (161 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (271 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (629 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (357 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (56 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (25 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (29 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((7, 5), .pdd (259 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (639 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (75) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (85) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (947 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (108) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (144) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (178) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (209) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i2_r5_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w17_8 chain_16_P_i2_r5 = true := by
  decide +kernel

def chain_16_P_i2_r6 : WIntervalChainRat := {
  r := 6,
  X := 375956480 / 1211,
  Dcell := 73429,
  W_lo := 31 / 16,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000],
    B' := 551,
    cert := { m := 1102, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 197750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 21 / 1000, 63 / 2000, 93 / 2000, 59 / 1000, 17 / 250, 19 / 250, 191 / 2000],
        ds := [27 / 500000, 2349 / 10000000, 3687 / 2500000, 22047 / 10000000, 29519 / 10000000, 39359 / 10000000, 52479 / 10000000, 17493 / 2500000, 33439 / 2500000],
        B' := 99877 / 200,
        cert := { m := 998, r := 77 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (147 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (307 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (407 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (41 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (269 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (201 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (28 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (87 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (533 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (199 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (19 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (71 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (58 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (203 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (157 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (587 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 311990000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 33 / 800, 213 / 4000, 133 / 2000, 323 / 4000, 77 / 800, 57 / 500],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 7559 / 2500000, 9071 / 2000000, 62541 / 10000000, 20847 / 2500000, 6949 / 625000, 74631 / 5000000],
        B' := 45701 / 100,
        cert := { m := 914, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 15), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (5 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (199 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (47 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (589 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (188 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (459 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (109 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (229 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (62 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (79 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (193 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (133 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (179 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (121 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (154 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (377 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (82 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (49 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (33) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (223 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (569 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (57 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (213 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (573 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (155 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (51 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (228 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (683 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (459 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i2_r6_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w17_8 chain_16_P_i2_r6 = true := by
  decide +kernel

def chain_16_P_i2_r7 : WIntervalChainRat := {
  r := 7,
  X := 2255738880 / 373,
  Dcell := 1101435,
  W_lo := 31 / 16,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000],
    B' := 106913 / 200,
    cert := { m := 1069, r := 13 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 19520000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 27 / 1000, 3 / 80, 213 / 4000, 8 / 125, 19 / 250, 77 / 800],
        ds := [27 / 500000, 1427 / 2500000, 10713 / 5000000, 3571 / 1250000, 42511 / 10000000, 28341 / 5000000, 75577 / 10000000, 34877 / 2500000],
        B' := 46219 / 100,
        cert := { m := 924, r := 19 / 50, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (36 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (43 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (47 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (72 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (117 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (163 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (429 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (43 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (287 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (431 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (599 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (197 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (607 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (911 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (127 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (73 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (179 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (12) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (18) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (217 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (273 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (107 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (179 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 2297900000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 33 / 800, 213 / 4000, 133 / 2000, 323 / 4000, 77 / 800],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 7559 / 2500000, 9071 / 2000000, 62541 / 10000000, 20847 / 2500000, 6949 / 625000],
        B' := 87773 / 200,
        cert := { m := 877, r := 73 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (59 / 50) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (127 / 50) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (91 / 20) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((3, 10), .pdd (271 / 50) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (847 / 100) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((4, 9), .pdd (21 / 2) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((4, 10), .pdd (25 / 2) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (183 / 10) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((6, 7), .pdd (132 / 5) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((6, 8), .pdd (174 / 5) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((6, 9), .pdd (431 / 10) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((6, 10), .pdd (257 / 5) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((7, 5), .pdd (203 / 10) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((7, 6), .pdd (169 / 5) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((7, 7), .pdd (487 / 10) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((7, 8), .pdd (641 / 10) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((7, 9), .pdd (159 / 2) { m := 924, r := 0, t := 1 } 463 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i2_r7_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w17_8 chain_16_P_i2_r7 = true := by
  decide +kernel

def chain_16_P_i2_r8 : WIntervalChainRat := {
  r := 8,
  X := 278151833600 / 1427,
  Dcell := 27163265,
  W_lo := 31 / 16,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000],
    B' := 12962 / 25,
    cert := { m := 1036, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1999500000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 1000, 123 / 4000, 33 / 800, 213 / 4000, 133 / 2000, 323 / 4000],
        ds := [27 / 500000, 5509 / 5000000, 6053 / 2500000, 32283 / 10000000, 9071 / 2000000, 12633 / 2000000, 4211 / 500000],
        B' := 17853 / 40,
        cert := { m := 892, r := 13 / 20, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (159 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (287 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (69 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (149 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (411 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (533 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (331 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (419 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (627 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (863 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (56 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (121 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (819 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (61 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (84 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (219 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (217 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (223 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (151 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (113 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (311 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i2_r8_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w17_8 chain_16_P_i2_r8 = true := by
  decide +kernel

def chain_16_P_i2_r9 : WIntervalChainRat := {
  r := 9,
  X := 787320000000000 / 2171,
  Dcell := 38443359375,
  W_lo := 31 / 16,
  W_hi := 17 / 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000],
    B' := 106257 / 200,
    cert := { m := 1062, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 7538000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 7 / 500, 29 / 1000, 33 / 800, 213 / 4000, 133 / 2000],
        ds := [27 / 500000, 3649 / 5000000, 25679 / 10000000, 34239 / 10000000, 11413 / 2500000, 63461 / 10000000],
        B' := 94121 / 200,
        cert := { m := 941, r := 21 / 100, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (133 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (8 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (167 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (67 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (467 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (121 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (97 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (563 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (763 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (491 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (51 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (473 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (11) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (149 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 3829700000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 33 / 800, 213 / 4000, 133 / 2000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 7559 / 2500000, 9071 / 2000000, 63461 / 10000000],
        B' := 45247 / 100,
        cert := { m := 904, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (41 / 20) { m := 941, r := 0, t := 1 } 471 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (123 / 25) { m := 941, r := 0, t := 1 } 471 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (52 / 5) { m := 941, r := 0, t := 1 } 471 0 0 1),
        ((3, 10), .pdd (113 / 10) { m := 941, r := 0, t := 1 } 471 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i2_r9_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w17_8 chain_16_P_i2_r9 = true := by
  decide +kernel

def caps_16_w19_8_pairs : List (ℕ × ℕ) :=
  [(41, 4000), (41, 2000), (123, 4000), (41, 1000), (211, 4000), (263, 4000), (2, 25), (191, 2000), (451, 4000), (53, 400), (311, 2000), (183, 1000), (87, 400), (529, 2000), (0, 1)]
def caps_16_w19_8 : List ℚ := ratCapsToList caps_16_w19_8_pairs
theorem caps_16_w19_8_ok : checkRatCapsNatDyadic 16 2048 19 8 caps_16_w19_8_pairs = true := by
  decide +kernel

def chain_16_P_i3_r4 : WIntervalChainRat := {
  r := 4,
  X := 28979200 / 56921,
  Dcell := 283,
  W_lo := 17 / 8,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000],
    B' := 113599 / 200,
    cert := { m := 1135, r := 99 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 3888000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 29 / 2000, 1 / 40, 73 / 2000, 93 / 2000, 59 / 1000, 143 / 2000, 19 / 250, 37 / 400, 11 / 102],
        ds := [27 / 500000, 1919 / 10000000, 1487 / 2500000, 3213 / 2000000, 1071 / 500000, 357 / 125000, 38081 / 10000000, 2031 / 400000, 67701 / 10000000, 50173 / 5000000, 26759 / 2000000],
        B' := 54653 / 100,
        cert := { m := 1093, r := 3 / 50, t := 2 }
      },
      closures := [
        ((3, 12), .pdd (27 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (91 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (41 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (121 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (101 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (61 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (59 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (227 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (437 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (461 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (109 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (529 / 250) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (701 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 265830000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 1 / 50, 33 / 1000, 93 / 2000, 59 / 1000, 19 / 250, 19 / 250, 199 / 2000, 199 / 2000, 117 / 1000],
        ds := [27 / 500000, 2349 / 10000000, 3277 / 2500000, 1951 / 1000000, 13007 / 5000000, 17343 / 5000000, 5781 / 1250000, 1927 / 312500, 82219 / 10000000, 54813 / 5000000, 75767 / 5000000],
        B' := 105513 / 200,
        cert := { m := 1055, r := 13 / 100, t := 2 }
      },
      closures := [
        ((2, 14), .pdd (137 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (181 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (73 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (531 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (223 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (15 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (113 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (196 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (371 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (156 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (939 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (543 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (54 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (181 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (69 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (137 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (184 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (19) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (137 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (111 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 24822000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 41 / 1000, 211 / 4000, 263 / 4000, 2 / 25, 191 / 2000, 43 / 400, 53 / 400, 27 / 200],
        ds := [27 / 500000, 1427 / 2500000, 9777 / 5000000, 26073 / 10000000, 8691 / 2500000, 46353 / 10000000, 12361 / 2000000, 82407 / 10000000, 27469 / 2500000, 73251 / 5000000, 24417 / 1250000],
        B' := 49899 / 100,
        cert := { m := 997, r := 49 / 50, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (69 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (33 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (113 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (291 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (92 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (233 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (117 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (349 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (239 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (617 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (779 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (271 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (459 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (343 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (47 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (241 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (499 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (423 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (63 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (173 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (419 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (433 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (147 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (219 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (791 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (163 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (277 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (88 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (51 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (211 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (83 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (24) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 697850000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 211 / 4000, 263 / 4000, 2 / 25, 191 / 2000, 451 / 4000, 53 / 400, 311 / 2000],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 14707 / 5000000, 22029 / 5000000, 2451 / 400000, 81701 / 10000000, 21787 / 2000000, 145247 / 10000000, 3027 / 156250, 264933 / 10000000],
        B' := 23373 / 50,
        cert := { m := 934, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (5 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (79 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (107 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (147 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (17 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (98 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (23 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((9, 4), .pdd (143 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (503 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (149 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (199 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 3), .pdd (98 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (293 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (103) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 13558000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 211 / 4000, 263 / 4000, 2 / 25, 191 / 2000, 451 / 4000, 53 / 400, 311 / 2000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14707 / 5000000, 22029 / 5000000, 2451 / 400000, 81701 / 10000000, 21787 / 2000000, 145247 / 10000000, 3027 / 156250, 264933 / 10000000],
        B' := 2296 / 5,
        cert := { m := 918, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (32 / 25) { m := 934, r := 0, t := 1 } 468 0 0 1),
        ((1, 14), .pdd (7 / 5) { m := 934, r := 0, t := 1 } 468 0 0 1),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i3_r4_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w19_8 chain_16_P_i3_r4 = true := by
  decide +kernel

def chain_16_P_i3_r5 : WIntervalChainRat := {
  r := 5,
  X := 54272000 / 4503,
  Dcell := 4240,
  W_lo := 17 / 8,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
    B' := 56129 / 100,
    cert := { m := 1122, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 1064400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 17 / 1000, 29 / 1000, 73 / 2000, 19 / 400, 59 / 1000, 19 / 250, 77 / 1000, 199 / 2000],
        ds := [27 / 500000, 1919 / 10000000, 4549 / 5000000, 8139 / 5000000, 4341 / 2000000, 28941 / 10000000, 38589 / 10000000, 51453 / 10000000, 17151 / 2500000, 79417 / 5000000],
        B' := 4237 / 8,
        cert := { m := 1059, r := 1 / 4, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (153 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (201 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (227 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (311 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (247 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (97 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (141 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (31 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (126 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (793 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (33 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (609 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (99 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (103 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (19 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (213 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (653 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (147 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (131 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (401 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 20329000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 1 / 25, 211 / 4000, 263 / 4000, 159 / 2000, 191 / 2000, 203 / 2000, 53 / 400],
        ds := [27 / 500000, 1427 / 2500000, 5209 / 2500000, 13891 / 5000000, 37043 / 10000000, 49391 / 10000000, 13171 / 2000000, 87807 / 10000000, 117077 / 10000000, 29013 / 1000000],
        B' := 2419 / 5,
        cert := { m := 967, r := 3 / 5, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (29 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (173 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (233 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (217 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (211 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (159 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (111 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (617 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (811 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (12 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (207 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (313 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (873 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (53 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (449 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (387 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (117 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (163 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (192 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (66 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (41 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (87 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (299 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (293 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (441 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (187 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 66127000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 211 / 4000, 263 / 4000, 2 / 25, 191 / 2000, 451 / 4000, 53 / 400],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14707 / 5000000, 22029 / 5000000, 2451 / 400000, 81701 / 10000000, 21787 / 2000000, 145247 / 10000000, 3027 / 156250],
        B' := 45547 / 100,
        cert := { m := 910, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (13 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 14), .pdd (71 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (319 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (267 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (621 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (353 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (56 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (25 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (29 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((7, 5), .pdd (258 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (641 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (377 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (428 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (191 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (108) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (146) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (181) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (212) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i3_r5_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w19_8 chain_16_P_i3_r5 = true := by
  decide +kernel

def chain_16_P_i3_r6 : WIntervalChainRat := {
  r := 6,
  X := 375956480 / 1211,
  Dcell := 73429,
  W_lo := 17 / 8,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000],
    B' := 551,
    cert := { m := 1102, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 197750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 21 / 1000, 63 / 2000, 93 / 2000, 59 / 1000, 17 / 250, 19 / 250, 191 / 2000],
        ds := [27 / 500000, 2349 / 10000000, 3687 / 2500000, 22047 / 10000000, 29519 / 10000000, 39359 / 10000000, 52479 / 10000000, 17493 / 2500000, 33439 / 2500000],
        B' := 99877 / 200,
        cert := { m := 998, r := 77 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (147 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (307 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (407 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (41 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (269 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (201 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (28 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (87 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (533 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (199 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (19 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (71 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (58 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (203 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (157 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (587 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 311990000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 211 / 4000, 263 / 4000, 2 / 25, 191 / 2000, 451 / 4000],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 14707 / 5000000, 22029 / 5000000, 2451 / 400000, 81701 / 10000000, 21787 / 2000000, 145247 / 10000000],
        B' := 45817 / 100,
        cert := { m := 916, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (5 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (199 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (47 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (297 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (463 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (11) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (233 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (63 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (161 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (98 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (68 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (183 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (124 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (158 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (193 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (84 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (251 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (337 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (228 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (291 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (291 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (87 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (293 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (396 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (53 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (236 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (707 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (951 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i3_r6_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w19_8 chain_16_P_i3_r6 = true := by
  decide +kernel

def chain_16_P_i3_r7 : WIntervalChainRat := {
  r := 7,
  X := 2255738880 / 373,
  Dcell := 1101435,
  W_lo := 17 / 8,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000],
    B' := 106913 / 200,
    cert := { m := 1069, r := 13 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 19520000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 27 / 1000, 3 / 80, 211 / 4000, 8 / 125, 19 / 250, 191 / 2000],
        ds := [27 / 500000, 1427 / 2500000, 10713 / 5000000, 3571 / 1250000, 42511 / 10000000, 28341 / 5000000, 75577 / 10000000, 33439 / 2500000],
        B' := 18501 / 40,
        cert := { m := 925, r := 1 / 20, t := 2 }
      },
      closures := [
        ((2, 13), .pdd (36 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (43 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (47 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (72 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (117 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (163 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (429 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (87 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (73 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (219 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (609 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (801 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (607 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (911 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (127 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (73 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (179 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (12) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (18) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (111 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (279 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (11) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (183 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 2396700000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 211 / 4000, 263 / 4000, 2 / 25, 191 / 2000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14707 / 5000000, 22029 / 5000000, 61613 / 10000000, 82229 / 10000000, 109639 / 10000000],
        B' := 21983 / 50,
        cert := { m := 879, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (121 / 100) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (259 / 100) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (117 / 25) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((3, 10), .pdd (111 / 20) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (441 / 50) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((4, 9), .pdd (109 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((4, 10), .pdd (129 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (98 / 5) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((6, 7), .pdd (281 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((6, 8), .pdd (367 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((6, 9), .pdd (227 / 5) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((6, 10), .pdd (539 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((7, 5), .pdd (219 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((7, 6), .pdd (361 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((7, 7), .pdd (517 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((7, 8), .pdd (677 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((7, 9), .pdd (418 / 5) { m := 925, r := 0, t := 1 } 463 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i3_r7_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w19_8 chain_16_P_i3_r7 = true := by
  decide +kernel

def chain_16_P_i3_r8 : WIntervalChainRat := {
  r := 8,
  X := 278151833600 / 1427,
  Dcell := 27163265,
  W_lo := 17 / 8,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000],
    B' := 12962 / 25,
    cert := { m := 1036, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1999500000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 1000, 123 / 4000, 41 / 1000, 211 / 4000, 263 / 4000, 2 / 25],
        ds := [27 / 500000, 5509 / 5000000, 23859 / 10000000, 31813 / 10000000, 22029 / 5000000, 61613 / 10000000, 83069 / 10000000],
        B' := 89421 / 200,
        cert := { m := 894, r := 21 / 100, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (159 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (287 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (69 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (207 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (537 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (167 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (213 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (319 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (877 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (57 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (124 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (839 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (25 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (173 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (112 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (111 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (913 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (77 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (231 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (159 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i3_r8_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w19_8 chain_16_P_i3_r8 = true := by
  decide +kernel

def chain_16_P_i3_r9 : WIntervalChainRat := {
  r := 9,
  X := 787320000000000 / 2171,
  Dcell := 38443359375,
  W_lo := 17 / 8,
  W_hi := 19 / 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000],
    B' := 106257 / 200,
    cert := { m := 1062, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 7538000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 7 / 500, 29 / 1000, 41 / 1000, 211 / 4000, 263 / 4000],
        ds := [27 / 500000, 3649 / 5000000, 6291 / 2500000, 2097 / 625000, 699 / 156250, 61613 / 10000000],
        B' := 47133 / 100,
        cert := { m := 942, r := 33 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (133 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (8 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (167 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (27 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (183 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (471 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (123 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (79 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (573 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (194 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (999 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (261 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (97 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (194 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (113 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (153 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 4191800000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 211 / 4000, 263 / 4000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14707 / 5000000, 22029 / 5000000, 61613 / 10000000],
        B' := 11329 / 25,
        cert := { m := 906, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (107 / 50) { m := 942, r := 0, t := 1 } 472 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (129 / 25) { m := 942, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (11) { m := 942, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (119 / 10) { m := 942, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i3_r9_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w19_8 chain_16_P_i3_r9 = true := by
  decide +kernel

def caps_16_w41_16_pairs : List (ℕ × ℕ) :=
  [(41, 4000), (41, 2000), (123, 4000), (41, 1000), (21, 400), (131, 2000), (159, 2000), (379, 4000), (14, 125), (527, 4000), (309, 2000), (727, 4000), (173, 800), (263, 1000), (0, 1)]
def caps_16_w41_16 : List ℚ := ratCapsToList caps_16_w41_16_pairs
theorem caps_16_w41_16_ok : checkRatCapsNatDyadic 16 2048 41 16 caps_16_w41_16_pairs = true := by
  decide +kernel

def chain_16_P_i4_r4 : WIntervalChainRat := {
  r := 4,
  X := 14489600 / 33173,
  Dcell := 283,
  W_lo := 19 / 8,
  W_hi := 41 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000],
    B' := 56677 / 100,
    cert := { m := 1133, r := 27 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 3888000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 29 / 2000, 1 / 40, 73 / 2000, 93 / 2000, 59 / 1000, 143 / 2000, 19 / 250, 37 / 400, 11 / 102],
        ds := [27 / 500000, 1919 / 10000000, 1487 / 2500000, 3213 / 2000000, 1071 / 500000, 357 / 125000, 38081 / 10000000, 2031 / 400000, 67701 / 10000000, 50173 / 5000000, 26759 / 2000000],
        B' := 109061 / 200,
        cert := { m := 1090, r := 61 / 100, t := 6 }
      },
      closures := [
        ((3, 12), .pdd (27 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (91 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (41 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (121 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (101 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (61 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (59 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (227 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (437 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (461 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (109 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (529 / 250) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (701 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 265830000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 1 / 50, 33 / 1000, 93 / 2000, 59 / 1000, 19 / 250, 19 / 250, 199 / 2000, 199 / 2000, 117 / 1000],
        ds := [27 / 500000, 2349 / 10000000, 3277 / 2500000, 1951 / 1000000, 13007 / 5000000, 17343 / 5000000, 5781 / 1250000, 1927 / 312500, 82219 / 10000000, 54813 / 5000000, 75767 / 5000000],
        B' := 105267 / 200,
        cert := { m := 1052, r := 67 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (137 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (181 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (73 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (531 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (223 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (15 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (113 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (196 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (371 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (156 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (939 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (543 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (54 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (181 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (69 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (137 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (184 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (19) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (137 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (111 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 24822000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 41 / 1000, 21 / 400, 131 / 2000, 159 / 2000, 379 / 4000, 43 / 400, 527 / 4000, 27 / 200],
        ds := [27 / 500000, 1427 / 2500000, 9777 / 5000000, 26073 / 10000000, 8691 / 2500000, 46353 / 10000000, 12361 / 2000000, 82407 / 10000000, 27469 / 2500000, 73251 / 5000000, 24417 / 1250000],
        B' := 99553 / 200,
        cert := { m := 995, r := 53 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (69 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (33 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (113 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (291 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (92 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (233 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (47 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (88 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (241 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (311 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (393 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (463 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (691 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (237 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (61 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (49 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (507 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (859 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (64 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (88 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (429 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (443 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (15) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (112 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (791 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (163 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (277 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (359 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (52 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (43 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (83 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (24) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 697850000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 21 / 400, 131 / 2000, 159 / 2000, 379 / 4000, 14 / 125, 527 / 4000, 309 / 2000],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 14707 / 5000000, 8601 / 2000000, 60397 / 10000000, 8053 / 1000000, 53687 / 5000000, 71583 / 5000000, 192543 / 10000000, 260461 / 10000000],
        B' := 18683 / 40,
        cert := { m := 934, r := 3 / 20, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (5 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (79 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (107 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (147 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (17 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (98 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (23 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((9, 4), .pdd (146 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (257 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (761 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (102) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 3), .pdd (201 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (601 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (106) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 15060000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 21 / 400, 131 / 2000, 159 / 2000, 379 / 4000, 14 / 125, 527 / 4000, 309 / 2000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14707 / 5000000, 8601 / 2000000, 60397 / 10000000, 8053 / 1000000, 53687 / 5000000, 71583 / 5000000, 192543 / 10000000, 260461 / 10000000],
        B' := 91763 / 200,
        cert := { m := 917, r := 63 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (121 / 100) { m := 934, r := 0, t := 1 } 468 0 0 1),
        ((1, 14), .pdd (133 / 100) { m := 934, r := 0, t := 1 } 468 0 0 1),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i4_r4_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w41_16 chain_16_P_i4_r4 = true := by
  decide +kernel

def chain_16_P_i4_r5 : WIntervalChainRat := {
  r := 5,
  X := 54272000 / 5103,
  Dcell := 4240,
  W_lo := 19 / 8,
  W_hi := 41 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
    B' := 56029 / 100,
    cert := { m := 1120, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 1064400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 17 / 1000, 29 / 1000, 73 / 2000, 19 / 400, 59 / 1000, 19 / 250, 77 / 1000, 199 / 2000],
        ds := [27 / 500000, 1919 / 10000000, 4549 / 5000000, 8139 / 5000000, 4341 / 2000000, 28941 / 10000000, 38589 / 10000000, 51453 / 10000000, 17151 / 2500000, 79417 / 5000000],
        B' := 4229 / 8,
        cert := { m := 1057, r := 1 / 4, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (153 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (201 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (227 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (311 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (247 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (97 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (141 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (31 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (126 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (793 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (33 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (609 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (99 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (103 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (19 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (213 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (653 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (147 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (131 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (401 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 20329000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 1 / 25, 21 / 400, 131 / 2000, 159 / 2000, 379 / 4000, 203 / 2000, 527 / 4000],
        ds := [27 / 500000, 1427 / 2500000, 5209 / 2500000, 13891 / 5000000, 37043 / 10000000, 49391 / 10000000, 13171 / 2000000, 87807 / 10000000, 117077 / 10000000, 70551 / 2500000],
        B' := 24151 / 50,
        cert := { m := 966, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 13), .pdd (29 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (173 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (233 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (217 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (53 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (321 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (112 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (311 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (409 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (121 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (417 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (631 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (44 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (61 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (53 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (449 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (387 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (117 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (163 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (371 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (157 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (27 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (41 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (41 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (87 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (299 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (299 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (899 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (19) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 67984000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 21 / 400, 131 / 2000, 159 / 2000, 379 / 4000, 14 / 125, 527 / 4000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14707 / 5000000, 8601 / 2000000, 60397 / 10000000, 8053 / 1000000, 53687 / 5000000, 71583 / 5000000, 192543 / 10000000],
        B' := 45517 / 100,
        cert := { m := 910, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (129 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 14), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (71 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (317 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (53 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (154 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (701 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (111 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (123 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (72 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((9, 4), .pdd (108) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (146) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (182) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (215) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i4_r5_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w41_16 chain_16_P_i4_r5 = true := by
  decide +kernel

def chain_16_P_i4_r6 : WIntervalChainRat := {
  r := 6,
  X := 1879782400 / 6459,
  Dcell := 73429,
  W_lo := 19 / 8,
  W_hi := 41 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000],
    B' := 110097 / 200,
    cert := { m := 1100, r := 97 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 197750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 21 / 1000, 63 / 2000, 93 / 2000, 59 / 1000, 17 / 250, 19 / 250, 191 / 2000],
        ds := [27 / 500000, 2349 / 10000000, 3687 / 2500000, 22047 / 10000000, 29519 / 10000000, 39359 / 10000000, 52479 / 10000000, 17493 / 2500000, 33439 / 2500000],
        B' := 49887 / 100,
        cert := { m := 997, r := 37 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (147 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (307 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (407 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (41 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (269 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (201 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (28 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (87 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (533 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (199 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (19 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (71 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (58 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (203 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (157 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (587 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 311990000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 21 / 400, 131 / 2000, 159 / 2000, 379 / 4000, 14 / 125],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 14707 / 5000000, 8601 / 2000000, 60397 / 10000000, 8053 / 1000000, 53687 / 5000000, 71583 / 5000000],
        B' := 45831 / 100,
        cert := { m := 916, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (5 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (199 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (47 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (297 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (463 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (11) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (939 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (127 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (81 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (99 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (137 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (37 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (159 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (389 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (17) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (51 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (343 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (463 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (591 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (297 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (89 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (599 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (809 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (27) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (241 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (361 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (971 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i4_r6_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w41_16 chain_16_P_i4_r6 = true := by
  decide +kernel

def chain_16_P_i4_r7 : WIntervalChainRat := {
  r := 7,
  X := 2255738880 / 373,
  Dcell := 1101435,
  W_lo := 19 / 8,
  W_hi := 41 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000],
    B' := 106913 / 200,
    cert := { m := 1069, r := 13 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 19520000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 27 / 1000, 3 / 80, 21 / 400, 8 / 125, 19 / 250, 379 / 4000],
        ds := [27 / 500000, 1427 / 2500000, 10713 / 5000000, 3571 / 1250000, 42511 / 10000000, 28341 / 5000000, 75577 / 10000000, 128049 / 10000000],
        B' := 3703 / 8,
        cert := { m := 925, r := 3 / 4, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (36 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (43 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (47 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (72 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (117 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (163 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (429 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (44 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (147 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (441 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (307 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (202 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (607 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (911 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (127 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (73 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (179 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (12) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (18) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (227 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (571 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (56 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (187 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 2503600000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 21 / 400, 131 / 2000, 159 / 2000, 379 / 4000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14707 / 5000000, 8601 / 2000000, 2421 / 400000, 807 / 100000, 107601 / 10000000],
        B' := 88059 / 200,
        cert := { m := 880, r := 59 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (123 / 100) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (53 / 20) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (481 / 100) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((3, 10), .pdd (57 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (911 / 100) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((4, 9), .pdd (56 / 5) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((4, 10), .pdd (133 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (207 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((6, 7), .pdd (147 / 5) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((6, 8), .pdd (383 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((6, 9), .pdd (471 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((6, 10), .pdd (557 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((7, 5), .pdd (47 / 2) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((7, 6), .pdd (192 / 5) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((7, 7), .pdd (109 / 2) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((7, 8), .pdd (71) { m := 925, r := 0, t := 1 } 463 0 0 1),
        ((7, 9), .pdd (873 / 10) { m := 925, r := 0, t := 1 } 463 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i4_r7_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w41_16 chain_16_P_i4_r7 = true := by
  decide +kernel

def chain_16_P_i4_r8 : WIntervalChainRat := {
  r := 8,
  X := 278151833600 / 1427,
  Dcell := 27163265,
  W_lo := 19 / 8,
  W_hi := 41 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000],
    B' := 12962 / 25,
    cert := { m := 1036, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1999500000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 1000, 123 / 4000, 41 / 1000, 21 / 400, 131 / 2000, 159 / 2000],
        ds := [27 / 500000, 5509 / 5000000, 23859 / 10000000, 31813 / 10000000, 8601 / 2000000, 6109 / 1000000, 40727 / 5000000],
        B' := 11188 / 25,
        cert := { m := 895, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 12), .pdd (159 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (287 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (69 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (207 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (537 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (167 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (43 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (643 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (177 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (23 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (169 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (63 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (87 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (113 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (451 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (927 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (157 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (117 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (323 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i4_r8_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w41_16 chain_16_P_i4_r8 = true := by
  decide +kernel

def chain_16_P_i4_r9 : WIntervalChainRat := {
  r := 9,
  X := 787320000000000 / 2171,
  Dcell := 38443359375,
  W_lo := 19 / 8,
  W_hi := 41 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000],
    B' := 106257 / 200,
    cert := { m := 1062, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 7538000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 7 / 500, 29 / 1000, 41 / 1000, 21 / 400, 131 / 2000],
        ds := [27 / 500000, 3649 / 5000000, 24907 / 10000000, 3321 / 1000000, 1107 / 250000, 61353 / 10000000],
        B' := 47161 / 100,
        cert := { m := 943, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (133 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (8 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (167 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (27 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (183 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (471 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (249 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (199 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (289 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (391 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (101 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (66 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (489 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (391 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (57 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (77 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 4341100000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 21 / 400, 131 / 2000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14707 / 5000000, 8601 / 2000000, 61353 / 10000000],
        B' := 90677 / 200,
        cert := { m := 906, r := 77 / 100, t := 8 }
      },
      closures := [
        ((1, 13), .pdd (217 / 100) { m := 943, r := 0, t := 1 } 472 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (21 / 4) { m := 943, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (113 / 10) { m := 943, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (121 / 10) { m := 943, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i4_r9_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w41_16 chain_16_P_i4_r9 = true := by
  decide +kernel

def caps_16_w45_16_pairs : List (ℕ × ℕ) :=
  [(41, 4000), (41, 2000), (123, 4000), (41, 1000), (209, 4000), (13, 200), (63, 800), (47, 500), (89, 800), (261, 2000), (613, 4000), (721, 4000), (859, 4000), (523, 2000), (0, 1)]
def caps_16_w45_16 : List ℚ := ratCapsToList caps_16_w45_16_pairs
theorem caps_16_w45_16_ok : checkRatCapsNatDyadic 16 2048 45 16 caps_16_w45_16_pairs = true := by
  decide +kernel

def chain_16_P_i5_r4 : WIntervalChainRat := {
  r := 4,
  X := 28979200 / 78179,
  Dcell := 283,
  W_lo := 41 / 16,
  W_hi := 45 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000],
    B' := 113091 / 200,
    cert := { m := 1130, r := 91 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 3888000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 29 / 2000, 1 / 40, 73 / 2000, 93 / 2000, 59 / 1000, 143 / 2000, 19 / 250, 37 / 400, 11 / 102],
        ds := [27 / 500000, 1919 / 10000000, 1487 / 2500000, 3213 / 2000000, 1071 / 500000, 357 / 125000, 38081 / 10000000, 2031 / 400000, 67701 / 10000000, 50173 / 5000000, 26759 / 2000000],
        B' := 108799 / 200,
        cert := { m := 1087, r := 99 / 100, t := 6 }
      },
      closures := [
        ((3, 12), .pdd (27 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (91 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (41 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (121 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (101 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (61 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (59 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (227 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (437 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (461 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (109 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (529 / 250) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (701 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 265830000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 1 / 50, 33 / 1000, 93 / 2000, 59 / 1000, 19 / 250, 19 / 250, 199 / 2000, 199 / 2000, 117 / 1000],
        ds := [27 / 500000, 2349 / 10000000, 3277 / 2500000, 1951 / 1000000, 13007 / 5000000, 17343 / 5000000, 5781 / 1250000, 1927 / 312500, 82219 / 10000000, 54813 / 5000000, 75767 / 5000000],
        B' := 21001 / 40,
        cert := { m := 1050, r := 1 / 20, t := 2 }
      },
      closures := [
        ((2, 14), .pdd (137 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (181 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (73 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (531 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (223 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (15 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (113 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (196 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (371 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (156 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (939 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (543 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (54 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (181 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (69 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (137 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (184 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (19) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (137 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (111 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 24822000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 41 / 1000, 209 / 4000, 13 / 200, 63 / 800, 47 / 500, 43 / 400, 261 / 2000, 27 / 200],
        ds := [27 / 500000, 1427 / 2500000, 9777 / 5000000, 26073 / 10000000, 8691 / 2500000, 46353 / 10000000, 12361 / 2000000, 82407 / 10000000, 27469 / 2500000, 73251 / 5000000, 24417 / 1250000],
        B' := 9929 / 20,
        cert := { m := 992, r := 9 / 10, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (69 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (33 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (113 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (291 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (92 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (233 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (237 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (71 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (243 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (627 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (198 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (139 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (47 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (703 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (963 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (62 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (251 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (519 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (879 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (131 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (18) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (219 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (453 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (153 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (229 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (791 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (163 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (277 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (371 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (54 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (111 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (83 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (24) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 697850000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 209 / 4000, 13 / 200, 63 / 800, 47 / 500, 89 / 800, 261 / 2000, 613 / 4000],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 14707 / 5000000, 20979 / 5000000, 29659 / 5000000, 79091 / 10000000, 21091 / 2000000, 140607 / 10000000, 46869 / 2500000, 129093 / 5000000],
        B' := 23341 / 50,
        cert := { m := 933, r := 16 / 25, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (5 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (79 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (107 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (147 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (17 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (98 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (23 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((9, 4), .pdd (149 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (105 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (777 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (104) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 3), .pdd (207 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (62) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (109) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 17189000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 209 / 4000, 13 / 200, 63 / 800, 47 / 500, 89 / 800, 261 / 2000, 613 / 4000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14707 / 5000000, 20979 / 5000000, 29659 / 5000000, 79091 / 10000000, 21091 / 2000000, 140607 / 10000000, 46869 / 2500000, 129093 / 5000000],
        B' := 11464 / 25,
        cert := { m := 917, r := 3 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (23 / 20) { m := 933, r := 0, t := 1 } 467 0 0 1),
        ((1, 14), .pdd (127 / 100) { m := 933, r := 0, t := 1 } 467 0 0 1),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i5_r4_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w45_16 chain_16_P_i5_r4 = true := by
  decide +kernel

def chain_16_P_i5_r5 : WIntervalChainRat := {
  r := 5,
  X := 434176000 / 42043,
  Dcell := 4240,
  W_lo := 41 / 16,
  W_hi := 45 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
    B' := 112011 / 200,
    cert := { m := 1120, r := 11 / 100, t := 2 }
  },
  steps := [
    {
      lamPrev := 1064400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 17 / 1000, 29 / 1000, 73 / 2000, 19 / 400, 59 / 1000, 19 / 250, 77 / 1000, 199 / 2000],
        ds := [27 / 500000, 1919 / 10000000, 4549 / 5000000, 8139 / 5000000, 4341 / 2000000, 28941 / 10000000, 38589 / 10000000, 51453 / 10000000, 17151 / 2500000, 79417 / 5000000],
        B' := 52839 / 100,
        cert := { m := 1056, r := 39 / 50, t := 6 }
      },
      closures := [
        ((3, 12), .pdd (153 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (201 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (227 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (311 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (247 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (97 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (141 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (31 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (126 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (793 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (33 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (609 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (99 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (103 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (19 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (213 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (653 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (147 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (131 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (401 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 20329000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 1 / 25, 209 / 4000, 13 / 200, 63 / 800, 47 / 500, 203 / 2000, 261 / 2000],
        ds := [27 / 500000, 1427 / 2500000, 5209 / 2500000, 13891 / 5000000, 37043 / 10000000, 49391 / 10000000, 13171 / 2000000, 87807 / 10000000, 117077 / 10000000, 269093 / 10000000],
        B' := 96633 / 200,
        cert := { m := 966, r := 33 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (29 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (173 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (233 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (217 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (107 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (81 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (451 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (627 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (206 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (123 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (106 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (321 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (447 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (62 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (217 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (23 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (198 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (12) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (167 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (379 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (803 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (69 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (209 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (41 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (87 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (299 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (309 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (93 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (197 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 71296000000000000000000000000,
      nextRow := {
        Rs := [1 / 100, 41 / 2000, 123 / 4000, 41 / 1000, 209 / 4000, 13 / 200, 63 / 800, 47 / 500, 89 / 800, 261 / 2000],
        ds := [3999 / 10000000, 1601 / 1250000, 2101 / 1000000, 14707 / 5000000, 20979 / 5000000, 29659 / 5000000, 79091 / 10000000, 21091 / 2000000, 140607 / 10000000, 46869 / 2500000],
        B' := 91239 / 200,
        cert := { m := 912, r := 39 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (129 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 14), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (14 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (157 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (261 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (152 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (693 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (109 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (61 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (71 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((9, 4), .pdd (107) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (146) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (182) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (215) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i5_r5_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w45_16 chain_16_P_i5_r5 = true := by
  decide +kernel

def chain_16_P_i5_r6 : WIntervalChainRat := {
  r := 6,
  X := 7519129600 / 26607,
  Dcell := 73429,
  W_lo := 41 / 16,
  W_hi := 45 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000],
    B' := 2201 / 4,
    cert := { m := 1100, r := 1 / 2, t := 4 }
  },
  steps := [
    {
      lamPrev := 197750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 21 / 1000, 63 / 2000, 93 / 2000, 59 / 1000, 17 / 250, 19 / 250, 191 / 2000],
        ds := [27 / 500000, 2349 / 10000000, 3687 / 2500000, 22047 / 10000000, 29519 / 10000000, 39359 / 10000000, 52479 / 10000000, 17493 / 2500000, 33439 / 2500000],
        B' := 99727 / 200,
        cert := { m := 997, r := 27 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (147 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (307 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (407 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (41 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (269 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (201 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (28 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (87 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (533 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (199 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (19 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (71 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (58 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (203 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (157 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (587 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 311990000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 209 / 4000, 13 / 200, 63 / 800, 47 / 500, 89 / 800],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 14707 / 5000000, 20979 / 5000000, 29701 / 5000000, 79203 / 10000000, 21121 / 2000000, 17701 / 1250000],
        B' := 91751 / 200,
        cert := { m := 917, r := 51 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (5 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (199 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (47 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (297 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (463 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (11) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (947 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (64 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (163 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (139 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (94 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (127 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (162 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (79 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (87 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (261 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (351 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (237 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (121 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (152 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (91 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (306 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (414 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (138 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (493 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (737 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (496 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i5_r6_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w45_16 chain_16_P_i5_r6 = true := by
  decide +kernel

def chain_16_P_i5_r7 : WIntervalChainRat := {
  r := 7,
  X := 2255738880 / 373,
  Dcell := 1101435,
  W_lo := 41 / 16,
  W_hi := 45 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000],
    B' := 106913 / 200,
    cert := { m := 1069, r := 13 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 19520000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 27 / 1000, 3 / 80, 209 / 4000, 8 / 125, 19 / 250, 47 / 500],
        ds := [27 / 500000, 1427 / 2500000, 10713 / 5000000, 3571 / 1250000, 42511 / 10000000, 28341 / 5000000, 75577 / 10000000, 122387 / 10000000],
        B' := 92647 / 200,
        cert := { m := 926, r := 47 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (36 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (43 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (47 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (72 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (117 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (163 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (429 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (177 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (297 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (89 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (619 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (163 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (607 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (911 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (127 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (73 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (179 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (12) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (18) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (58 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (146 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (23 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (96 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 2619400000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 209 / 4000, 13 / 200, 63 / 800, 47 / 500],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14707 / 5000000, 20979 / 5000000, 29701 / 5000000, 79203 / 10000000, 21121 / 2000000],
        B' := 22047 / 50,
        cert := { m := 881, r := 22 / 25, t := 8 }
      },
      closures := [
        ((1, 13), .pdd (5 / 4) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (68 / 25) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (99 / 20) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((3, 10), .pdd (117 / 20) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (471 / 50) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((4, 9), .pdd (23 / 2) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((4, 10), .pdd (68 / 5) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (22) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((6, 7), .pdd (31) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((6, 8), .pdd (201 / 5) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((6, 9), .pdd (493 / 10) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((6, 10), .pdd (581 / 10) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((7, 5), .pdd (51 / 2) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((7, 6), .pdd (411 / 10) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((7, 7), .pdd (58) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((7, 8), .pdd (751 / 10) { m := 926, r := 0, t := 1 } 464 0 0 1),
        ((7, 9), .pdd (92) { m := 926, r := 0, t := 1 } 464 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i5_r7_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w45_16 chain_16_P_i5_r7 = true := by
  decide +kernel

def chain_16_P_i5_r8 : WIntervalChainRat := {
  r := 8,
  X := 278151833600 / 1427,
  Dcell := 27163265,
  W_lo := 41 / 16,
  W_hi := 45 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000],
    B' := 12962 / 25,
    cert := { m := 1036, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1999500000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 1000, 123 / 4000, 41 / 1000, 209 / 4000, 13 / 200, 63 / 800],
        ds := [27 / 500000, 5509 / 5000000, 5937 / 2500000, 1979 / 625000, 42219 / 10000000, 11901 / 2000000, 3967 / 500000],
        B' := 89633 / 200,
        cert := { m := 896, r := 33 / 100, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (159 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (287 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (69 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (207 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (537 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (167 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (217 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (162 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (223 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (58 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (127 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (859 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (64 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (177 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (229 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (461 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (237 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (16) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (24) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (33) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i5_r8_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w45_16 chain_16_P_i5_r8 = true := by
  decide +kernel

def chain_16_P_i5_r9 : WIntervalChainRat := {
  r := 9,
  X := 787320000000000 / 2171,
  Dcell := 38443359375,
  W_lo := 41 / 16,
  W_hi := 45 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000],
    B' := 106257 / 200,
    cert := { m := 1062, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 7538000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 7 / 500, 29 / 1000, 41 / 1000, 209 / 4000, 13 / 200],
        ds := [27 / 500000, 3649 / 5000000, 24653 / 10000000, 32871 / 10000000, 10957 / 2500000, 59791 / 10000000],
        B' := 23603 / 50,
        cert := { m := 944, r := 3 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (133 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (8 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (167 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (27 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (183 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (471 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (251 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (401 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (291 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (789 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (51 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (67 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (497 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (159 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (23 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (78 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 4593700000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 209 / 4000, 13 / 200],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14707 / 5000000, 20979 / 5000000, 59791 / 10000000],
        B' := 45379 / 100,
        cert := { m := 907, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (221 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (537 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (58 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (25 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i5_r9_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w45_16 chain_16_P_i5_r9 = true := by
  decide +kernel

def caps_16_w53_16_pairs : List (ℕ × ℕ) :=
  [(41, 4000), (41, 2000), (123, 4000), (41, 1000), (207, 4000), (8, 125), (311, 4000), (371, 4000), (439, 4000), (103, 800), (121, 800), (89, 500), (53, 250), (517, 2000), (0, 1)]
def caps_16_w53_16 : List ℚ := ratCapsToList caps_16_w53_16_pairs
theorem caps_16_w53_16_ok : checkRatCapsNatDyadic 16 2048 53 16 caps_16_w53_16_pairs = true := by
  decide +kernel

def chain_16_P_i6_r4 : WIntervalChainRat := {
  r := 4,
  X := 5795840 / 19301,
  Dcell := 283,
  W_lo := 45 / 16,
  W_hi := 53 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000],
    B' := 56377 / 100,
    cert := { m := 1127, r := 27 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 3888000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 29 / 2000, 1 / 40, 73 / 2000, 93 / 2000, 59 / 1000, 143 / 2000, 19 / 250, 37 / 400, 11 / 102],
        ds := [27 / 500000, 1919 / 10000000, 1487 / 2500000, 3213 / 2000000, 1071 / 500000, 357 / 125000, 38081 / 10000000, 2031 / 400000, 67701 / 10000000, 50173 / 5000000, 26759 / 2000000],
        B' := 54231 / 100,
        cert := { m := 1084, r := 31 / 50, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (27 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (91 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (41 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (121 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (101 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (61 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (59 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (227 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (437 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (461 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (109 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (529 / 250) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (701 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 265830000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 1 / 50, 33 / 1000, 93 / 2000, 59 / 1000, 19 / 250, 19 / 250, 199 / 2000, 199 / 2000, 117 / 1000],
        ds := [27 / 500000, 2349 / 10000000, 3277 / 2500000, 1951 / 1000000, 13007 / 5000000, 17343 / 5000000, 5781 / 1250000, 1927 / 312500, 82219 / 10000000, 54813 / 5000000, 75767 / 5000000],
        B' := 26167 / 50,
        cert := { m := 1046, r := 17 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (137 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (181 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (73 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (531 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (223 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (15 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (113 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (196 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (371 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (156 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (939 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (543 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (54 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (181 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (69 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (137 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (184 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (19) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (137 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (111 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 24822000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 41 / 1000, 207 / 4000, 8 / 125, 311 / 4000, 371 / 4000, 43 / 400, 103 / 800, 27 / 200],
        ds := [27 / 500000, 1427 / 2500000, 9777 / 5000000, 26073 / 10000000, 8691 / 2500000, 46353 / 10000000, 12361 / 2000000, 82407 / 10000000, 27469 / 2500000, 73251 / 5000000, 24417 / 1250000],
        B' := 98953 / 200,
        cert := { m := 989, r := 53 / 100, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (69 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (33 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (113 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (291 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (92 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (233 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (241 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (361 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (247 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (319 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (403 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (287 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (243 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (363 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (199 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (64 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (259 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (107 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (907 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (27 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (93 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (91 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (47 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (159 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (119 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (791 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (163 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (277 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (389 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (113 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (233 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (83 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (24) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 697850000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 207 / 4000, 8 / 125, 311 / 4000, 371 / 4000, 439 / 4000, 103 / 800, 121 / 800],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 14707 / 5000000, 19939 / 5000000, 56711 / 10000000, 38507 / 5000000, 51343 / 5000000, 27383 / 2000000, 91277 / 5000000, 125987 / 5000000],
        B' := 9339 / 20,
        cert := { m := 933, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (5 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (79 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (107 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (147 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (17 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (98 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (23 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((9, 4), .pdd (311 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (547 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (811 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (108) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 3), .pdd (109 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (326 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (115) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 21560000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 207 / 4000, 8 / 125, 311 / 4000, 371 / 4000, 439 / 4000, 103 / 800, 121 / 800],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14707 / 5000000, 19939 / 5000000, 56711 / 10000000, 38507 / 5000000, 51343 / 5000000, 27383 / 2000000, 91277 / 5000000, 125987 / 5000000],
        B' := 91737 / 200,
        cert := { m := 917, r := 37 / 100, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (111 / 100) { m := 933, r := 0, t := 1 } 467 0 0 1),
        ((1, 14), .pdd (123 / 100) { m := 933, r := 0, t := 1 } 467 0 0 1),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i6_r4_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w53_16 chain_16_P_i6_r4 = true := by
  decide +kernel

def chain_16_P_i6_r5 : WIntervalChainRat := {
  r := 5,
  X := 21708800 / 2421,
  Dcell := 4240,
  W_lo := 45 / 16,
  W_hi := 53 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
    B' := 22357 / 40,
    cert := { m := 1117, r := 17 / 20, t := 6 }
  },
  steps := [
    {
      lamPrev := 1064400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 17 / 1000, 29 / 1000, 73 / 2000, 19 / 400, 59 / 1000, 19 / 250, 77 / 1000, 199 / 2000],
        ds := [27 / 500000, 1919 / 10000000, 4549 / 5000000, 8139 / 5000000, 4341 / 2000000, 28941 / 10000000, 38589 / 10000000, 51453 / 10000000, 17151 / 2500000, 79417 / 5000000],
        B' := 26363 / 50,
        cert := { m := 1054, r := 13 / 25, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (153 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (201 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (227 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (311 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (247 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (97 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (141 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (31 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (126 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (793 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (33 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (609 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (99 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (103 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (19 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (213 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (653 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (147 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (131 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (401 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 20329000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 1 / 25, 207 / 4000, 8 / 125, 311 / 4000, 371 / 4000, 203 / 2000, 103 / 800],
        ds := [27 / 500000, 1427 / 2500000, 5209 / 2500000, 13891 / 5000000, 37043 / 10000000, 49391 / 10000000, 13171 / 2000000, 87807 / 10000000, 117077 / 10000000, 250947 / 10000000],
        B' := 96519 / 200,
        cert := { m := 965, r := 19 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (29 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (173 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (233 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (217 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (109 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (329 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (459 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (319 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (419 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (127 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (219 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (663 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (231 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (64 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (56 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (237 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (409 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (62 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (86 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (197 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (833 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (72 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (217 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (41 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (87 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (299 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (81 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (39 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (103 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 76452000000000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 207 / 4000, 8 / 125, 311 / 4000, 371 / 4000, 439 / 4000, 103 / 800],
        ds := [3609 / 10000000, 6599 / 5000000, 2101 / 1000000, 14707 / 5000000, 19939 / 5000000, 56711 / 10000000, 38507 / 5000000, 51343 / 5000000, 27383 / 2000000, 91277 / 5000000],
        B' := 22863 / 50,
        cert := { m := 914, r := 13 / 25, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (129 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 14), .pdd (71 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (11 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (77 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (511 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (597 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (53 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (119 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (139 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((9, 4), .pdd (106) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (146) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (184) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (218) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i6_r5_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w53_16 chain_16_P_i6_r5 = true := by
  decide +kernel

def chain_16_P_i6_r6 : WIntervalChainRat := {
  r := 6,
  X := 1503825920 / 5457,
  Dcell := 73429,
  W_lo := 45 / 16,
  W_hi := 53 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000],
    B' := 11001 / 20,
    cert := { m := 1100, r := 1 / 10, t := 2 }
  },
  steps := [
    {
      lamPrev := 197750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 21 / 1000, 63 / 2000, 93 / 2000, 59 / 1000, 17 / 250, 19 / 250, 191 / 2000],
        ds := [27 / 500000, 2349 / 10000000, 3687 / 2500000, 22047 / 10000000, 29519 / 10000000, 39359 / 10000000, 52479 / 10000000, 17493 / 2500000, 33439 / 2500000],
        B' := 99687 / 200,
        cert := { m := 996, r := 87 / 100, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (147 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (307 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (407 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (41 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (269 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (201 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (28 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (87 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (533 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (199 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (19 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (71 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (58 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (203 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (157 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (587 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 311990000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 207 / 4000, 8 / 125, 311 / 4000, 371 / 4000, 439 / 4000],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 14707 / 5000000, 19939 / 5000000, 56711 / 10000000, 77247 / 10000000, 25749 / 2500000, 68843 / 5000000],
        B' := 91991 / 200,
        cert := { m := 919, r := 91 / 100, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (5 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (199 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (47 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (297 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (463 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (11) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (963 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (13) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (83 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (203 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (72 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (97 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (131 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (167 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (204 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (18) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (269 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (181 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (489 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (312 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (158 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (236 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (318 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (859 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (144 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (257 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (769 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (104) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 2543400000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 207 / 4000, 8 / 125, 311 / 4000, 371 / 4000, 439 / 4000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14707 / 5000000, 19939 / 5000000, 56711 / 10000000, 77247 / 10000000, 25749 / 2500000, 68843 / 5000000],
        B' := 90339 / 200,
        cert := { m := 903, r := 39 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (122 / 125) { m := 919, r := 0, t := 1 } 460 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i6_r6_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w53_16 chain_16_P_i6_r6 = true := by
  decide +kernel

def chain_16_P_i6_r7 : WIntervalChainRat := {
  r := 7,
  X := 2255738880 / 373,
  Dcell := 1101435,
  W_lo := 45 / 16,
  W_hi := 53 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000],
    B' := 106913 / 200,
    cert := { m := 1069, r := 13 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 19520000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 27 / 1000, 3 / 80, 207 / 4000, 8 / 125, 19 / 250, 371 / 4000],
        ds := [27 / 500000, 1427 / 2500000, 10713 / 5000000, 3571 / 1250000, 42511 / 10000000, 28341 / 5000000, 75577 / 10000000, 113051 / 10000000],
        B' := 46387 / 100,
        cert := { m := 927, r := 37 / 50, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (36 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (43 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (47 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (72 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (117 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (163 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (429 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (9 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (151 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (453 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (63 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (829 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (607 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (911 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (127 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (73 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (179 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (12) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (18) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (241 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (303 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (119 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (199 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 2835700000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 207 / 4000, 8 / 125, 311 / 4000, 371 / 4000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14707 / 5000000, 19939 / 5000000, 56711 / 10000000, 77247 / 10000000, 25749 / 2500000],
        B' := 11053 / 25,
        cert := { m := 884, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (13 / 10) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (283 / 100) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (261 / 50) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((3, 10), .pdd (153 / 25) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (999 / 100) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((4, 9), .pdd (61 / 5) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((4, 10), .pdd (143 / 10) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((7, 5), .pdd (146 / 5) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((7, 6), .pdd (461 / 10) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((7, 7), .pdd (641 / 10) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((7, 8), .pdd (411 / 5) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((7, 9), .pdd (100) { m := 927, r := 0, t := 1 } 464 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i6_r7_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w53_16 chain_16_P_i6_r7 = true := by
  decide +kernel

def chain_16_P_i6_r8 : WIntervalChainRat := {
  r := 8,
  X := 278151833600 / 1427,
  Dcell := 27163265,
  W_lo := 45 / 16,
  W_hi := 53 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000],
    B' := 12962 / 25,
    cert := { m := 1036, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1999500000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 1000, 123 / 4000, 41 / 1000, 207 / 4000, 8 / 125, 311 / 4000],
        ds := [27 / 500000, 5509 / 5000000, 11621 / 5000000, 3099 / 1000000, 1033 / 250000, 56711 / 10000000, 38977 / 5000000],
        B' := 89841 / 200,
        cert := { m := 898, r := 41 / 100, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (159 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (287 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (69 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (207 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (537 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (167 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (441 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (659 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (907 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (59 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (131 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (887 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (133 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (183 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (237 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 5), .pdd (119 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (979 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (83 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (124 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (341 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i6_r8_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w53_16 chain_16_P_i6_r8 = true := by
  decide +kernel

def chain_16_P_i6_r9 : WIntervalChainRat := {
  r := 9,
  X := 787320000000000 / 2171,
  Dcell := 38443359375,
  W_lo := 45 / 16,
  W_hi := 53 / 16,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000],
    B' := 106257 / 200,
    cert := { m := 1062, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 7538000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 7 / 500, 29 / 1000, 41 / 1000, 207 / 4000, 8 / 125],
        ds := [27 / 500000, 3649 / 5000000, 4813 / 2000000, 32087 / 10000000, 42783 / 10000000, 11409 / 2000000],
        B' := 94603 / 200,
        cert := { m := 946, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 12), .pdd (133 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (8 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (167 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (27 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (183 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (471 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (51 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (102 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (148 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (401 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (103 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (277 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (513 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (821 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (119 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (161 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 5176400000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 207 / 4000, 8 / 125],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14707 / 5000000, 19939 / 5000000, 56711 / 10000000],
        B' := 22731 / 50,
        cert := { m := 909, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (54 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (261 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (56 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i6_r9_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w53_16 chain_16_P_i6_r9 = true := by
  decide +kernel

def caps_16_w17_4_pairs : List (ℕ × ℕ) :=
  [(41, 4000), (41, 2000), (123, 4000), (41, 1000), (103, 2000), (253, 4000), (19, 250), (363, 4000), (43, 400), (101, 800), (593, 4000), (699, 4000), (417, 2000), (1019, 4000), (0, 1)]
def caps_16_w17_4 : List ℚ := ratCapsToList caps_16_w17_4_pairs
theorem caps_16_w17_4_ok : checkRatCapsNatDyadic 16 2048 17 4 caps_16_w17_4_pairs = true := by
  decide +kernel

def chain_16_P_i7_r4 : WIntervalChainRat := {
  r := 4,
  X := 2897920 / 14377,
  Dcell := 283,
  W_lo := 53 / 16,
  W_hi := 17 / 4,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000],
    B' := 28029 / 50,
    cert := { m := 1121, r := 4 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 3888000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 29 / 2000, 1 / 40, 73 / 2000, 93 / 2000, 59 / 1000, 143 / 2000, 19 / 250, 37 / 400, 11 / 102],
        ds := [27 / 500000, 1919 / 10000000, 1487 / 2500000, 3213 / 2000000, 1071 / 500000, 357 / 125000, 38081 / 10000000, 2031 / 400000, 67701 / 10000000, 50173 / 5000000, 26759 / 2000000],
        B' := 13478 / 25,
        cert := { m := 1078, r := 6 / 25, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (27 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (91 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (41 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (121 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (101 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (61 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (59 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (227 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (437 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (461 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (109 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (529 / 250) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (701 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 265830000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 1 / 50, 33 / 1000, 93 / 2000, 59 / 1000, 19 / 250, 19 / 250, 199 / 2000, 199 / 2000, 117 / 1000],
        ds := [27 / 500000, 2349 / 10000000, 3277 / 2500000, 1951 / 1000000, 13007 / 5000000, 17343 / 5000000, 5781 / 1250000, 1927 / 312500, 82219 / 10000000, 54813 / 5000000, 75767 / 5000000],
        B' := 10403 / 20,
        cert := { m := 1040, r := 3 / 10, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (137 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (181 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (73 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (531 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (223 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (15 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (113 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (196 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (371 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (156 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (939 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (543 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (54 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (181 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (69 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (137 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (184 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (19) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (137 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (111 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 24822000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 41 / 1000, 103 / 2000, 253 / 4000, 19 / 250, 363 / 4000, 43 / 400, 101 / 800, 27 / 200],
        ds := [27 / 500000, 1427 / 2500000, 9777 / 5000000, 26073 / 10000000, 8691 / 2500000, 46353 / 10000000, 12361 / 2000000, 82407 / 10000000, 27469 / 2500000, 73251 / 5000000, 24417 / 1250000],
        B' := 24579 / 50,
        cert := { m := 983, r := 4 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (69 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (33 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (113 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (291 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (92 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (233 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (61 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (91 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (499 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (161 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (813 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (147 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (249 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (186 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (51 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (66 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (121 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (169 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (253 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (791 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (163 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (277 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (417 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (249 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (83 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (24) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 697850000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 253 / 4000, 19 / 250, 363 / 4000, 43 / 400, 101 / 800, 593 / 4000],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6693 / 1250000, 2231 / 312500, 24593 / 2500000, 66023 / 5000000, 88031 / 5000000, 48307 / 2000000],
        B' := 46631 / 100,
        cert := { m := 932, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (5 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (79 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (107 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (147 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (17 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (98 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (23 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((11, 3), .pdd (47 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (141 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (124) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 29645000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 253 / 4000, 19 / 250, 363 / 4000, 43 / 400, 101 / 800, 593 / 4000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6693 / 1250000, 2231 / 312500, 24593 / 2500000, 66023 / 5000000, 88031 / 5000000, 48307 / 2000000],
        B' := 91609 / 200,
        cert := { m := 916, r := 9 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (983 / 1000) { m := 932, r := 0, t := 1 } 467 0 0 1),
        ((1, 14), .pdd (11 / 10) { m := 932, r := 0, t := 1 } 467 0 0 1),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i7_r4_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w17_4 chain_16_P_i7_r4 = true := by
  decide +kernel

def chain_16_P_i7_r5 : WIntervalChainRat := {
  r := 5,
  X := 217088000 / 36067,
  Dcell := 4240,
  W_lo := 53 / 16,
  W_hi := 17 / 4,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
    B' := 111147 / 200,
    cert := { m := 1111, r := 47 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1064400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 17 / 1000, 29 / 1000, 73 / 2000, 19 / 400, 59 / 1000, 19 / 250, 77 / 1000, 199 / 2000],
        ds := [27 / 500000, 1919 / 10000000, 4549 / 5000000, 8139 / 5000000, 4341 / 2000000, 28941 / 10000000, 38589 / 10000000, 51453 / 10000000, 17151 / 2500000, 79417 / 5000000],
        B' := 52407 / 100,
        cert := { m := 1048, r := 7 / 50, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (153 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (201 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (227 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (311 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (247 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (97 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (141 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (31 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (126 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (793 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (33 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (609 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (99 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (103 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (19 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (213 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (653 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (147 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (131 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (401 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 20329000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 1 / 25, 103 / 2000, 253 / 4000, 19 / 250, 363 / 4000, 203 / 2000, 101 / 800],
        ds := [27 / 500000, 1427 / 2500000, 5209 / 2500000, 13891 / 5000000, 37043 / 10000000, 49391 / 10000000, 13171 / 2000000, 87807 / 10000000, 117077 / 10000000, 225449 / 10000000],
        B' := 24013 / 50,
        cert := { m := 960, r := 13 / 25, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (29 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (173 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (233 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (217 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (83 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (463 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (643 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (423 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (261 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (449 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (34 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (947 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (66 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (501 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (173 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (131 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (91 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (209 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (443 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (153 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (231 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (41 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (87 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (299 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (87 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (52 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (221 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 85098000000000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 253 / 4000, 19 / 250, 363 / 4000, 43 / 400, 101 / 800],
        ds := [3239 / 10000000, 106 / 78125, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6693 / 1250000, 2231 / 312500, 24593 / 2500000, 66023 / 5000000, 88031 / 5000000],
        B' := 18277 / 40,
        cert := { m := 913, r := 17 / 20, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (129 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 14), .pdd (71 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (67 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (247 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (579 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (331 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (51 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (23 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (27 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((9, 4), .pdd (105) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (147) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (187) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (223) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i7_r5_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w17_4 chain_16_P_i7_r5 = true := by
  decide +kernel

def chain_16_P_i7_r6 : WIntervalChainRat := {
  r := 6,
  X := 234972800 / 1131,
  Dcell := 73429,
  W_lo := 53 / 16,
  W_hi := 17 / 4,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000],
    B' := 54779 / 100,
    cert := { m := 1095, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 197750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 21 / 1000, 63 / 2000, 93 / 2000, 59 / 1000, 17 / 250, 19 / 250, 191 / 2000],
        ds := [27 / 500000, 2349 / 10000000, 3687 / 2500000, 22047 / 10000000, 29519 / 10000000, 39359 / 10000000, 52479 / 10000000, 17493 / 2500000, 33439 / 2500000],
        B' := 19847 / 40,
        cert := { m := 992, r := 7 / 20, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (147 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (307 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (407 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (41 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (269 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (201 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (28 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (87 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (533 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (199 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (19 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (71 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (58 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (203 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (157 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (587 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 311990000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 253 / 4000, 19 / 250, 363 / 4000, 43 / 400],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6693 / 1250000, 2231 / 312500, 24593 / 2500000, 66407 / 5000000],
        B' := 91933 / 200,
        cert := { m := 919, r := 33 / 100, t := 4 }
      },
      closures := [
        ((1, 15), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (5 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (199 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (47 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (297 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (463 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (11) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (243 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (131 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (84 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (41 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (74 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (199 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (269 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (343 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (419 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (142 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (383 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (517 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (66) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (168 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (251 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (338 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (913 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (307 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (549 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (821 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (111) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 3252100000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 253 / 4000, 19 / 250, 363 / 4000, 43 / 400],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6693 / 1250000, 2231 / 312500, 24593 / 2500000, 66407 / 5000000],
        B' := 2257 / 5,
        cert := { m := 902, r := 4 / 5, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (181 / 200) { m := 919, r := 0, t := 1 } 460 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i7_r6_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w17_4 chain_16_P_i7_r6 = true := by
  decide +kernel

def chain_16_P_i7_r7 : WIntervalChainRat := {
  r := 7,
  X := 56393472000 / 10169,
  Dcell := 1101435,
  W_lo := 53 / 16,
  W_hi := 17 / 4,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000],
    B' := 4271 / 8,
    cert := { m := 1067, r := 3 / 4, t := 4 }
  },
  steps := [
    {
      lamPrev := 19520000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 27 / 1000, 3 / 80, 103 / 2000, 253 / 4000, 19 / 250, 363 / 4000],
        ds := [27 / 500000, 1427 / 2500000, 10713 / 5000000, 3571 / 1250000, 42141 / 10000000, 56189 / 10000000, 74919 / 10000000, 99893 / 10000000],
        B' := 23219 / 50,
        cert := { m := 928, r := 19 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (36 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (43 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (47 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (72 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (117 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (163 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (429 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (91 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (76 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (114 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (127 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (209 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (93 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (311 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (467 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (13) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (73 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (179 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (12) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (18) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (64 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (161 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (63 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (106 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 3294500000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 253 / 4000, 19 / 250, 363 / 4000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6693 / 1250000, 2231 / 312500, 24593 / 2500000],
        B' := 88621 / 200,
        cert := { m := 886, r := 21 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (131 / 100) { m := 928, r := 0, t := 1 } 465 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (143 / 50) { m := 928, r := 0, t := 1 } 465 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (529 / 100) { m := 928, r := 0, t := 1 } 465 0 0 1),
        ((3, 10), .pdd (31 / 5) { m := 928, r := 0, t := 1 } 465 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (51 / 5) { m := 928, r := 0, t := 1 } 465 0 0 1),
        ((4, 9), .pdd (123 / 10) { m := 928, r := 0, t := 1 } 465 0 0 1),
        ((4, 10), .pdd (72 / 5) { m := 928, r := 0, t := 1 } 465 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i7_r7_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w17_4 chain_16_P_i7_r7 = true := by
  decide +kernel

def chain_16_P_i7_r8 : WIntervalChainRat := {
  r := 8,
  X := 278151833600 / 1427,
  Dcell := 27163265,
  W_lo := 53 / 16,
  W_hi := 17 / 4,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000],
    B' := 12962 / 25,
    cert := { m := 1036, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1999500000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 1000, 123 / 4000, 41 / 1000, 103 / 2000, 253 / 4000, 19 / 250],
        ds := [27 / 500000, 5509 / 5000000, 569 / 250000, 30347 / 10000000, 40463 / 10000000, 53951 / 10000000, 14387 / 2000000],
        B' := 1803 / 4,
        cert := { m := 901, r := 1 / 2, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (159 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (287 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (69 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (207 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (537 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (167 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (89 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (133 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (183 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (119 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (269 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (91 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (68 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (187 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (243 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (103 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (35 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (131 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (36) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i7_r8_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w17_4 chain_16_P_i7_r8 = true := by
  decide +kernel

def chain_16_P_i7_r9 : WIntervalChainRat := {
  r := 9,
  X := 787320000000000 / 2171,
  Dcell := 38443359375,
  W_lo := 53 / 16,
  W_hi := 17 / 4,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000],
    B' := 106257 / 200,
    cert := { m := 1062, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 7538000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 7 / 500, 29 / 1000, 41 / 1000, 103 / 2000, 253 / 4000],
        ds := [27 / 500000, 3649 / 5000000, 5869 / 2500000, 15651 / 5000000, 5217 / 1250000, 55649 / 10000000],
        B' := 47381 / 100,
        cert := { m := 947, r := 31 / 50, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (133 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (8 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (167 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (27 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (183 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (471 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (257 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (103 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (597 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (809 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (52 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (71 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (263 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (421 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (61 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (33 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 5715600000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 253 / 4000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 53927 / 10000000],
        B' := 91049 / 200,
        cert := { m := 910, r := 49 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (211 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (509 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (54 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (117 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i7_r9_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w17_4 chain_16_P_i7_r9 = true := by
  decide +kernel

def chain_16_P_i8_r4 : WIntervalChainRat := {
  r := 4,
  X := 5795840 / 57319,
  Dcell := 283,
  W_lo := 17 / 4,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000],
    B' := 111013 / 200,
    cert := { m := 1110, r := 13 / 100, t := 2 }
  },
  steps := [
    {
      lamPrev := 3888000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 29 / 2000, 1 / 40, 73 / 2000, 93 / 2000, 59 / 1000, 143 / 2000, 19 / 250, 37 / 400, 11 / 102],
        ds := [27 / 500000, 1919 / 10000000, 1487 / 2500000, 3213 / 2000000, 1071 / 500000, 357 / 125000, 38081 / 10000000, 2031 / 400000, 67701 / 10000000, 50173 / 5000000, 26759 / 2000000],
        B' := 2668 / 5,
        cert := { m := 1067, r := 1 / 5, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (27 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (91 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (41 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (121 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (101 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (61 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (59 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (227 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (437 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (461 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (109 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (529 / 250) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (701 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 265830000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 1 / 50, 33 / 1000, 93 / 2000, 59 / 1000, 303 / 4000, 19 / 250, 199 / 2000, 199 / 2000, 117 / 1000],
        ds := [27 / 500000, 2349 / 10000000, 3277 / 2500000, 1951 / 1000000, 13007 / 5000000, 17343 / 5000000, 5781 / 1250000, 1927 / 312500, 82219 / 10000000, 54813 / 5000000, 75767 / 5000000],
        B' := 51463 / 100,
        cert := { m := 1029, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (137 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (181 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (73 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (203 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (363 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (531 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (223 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (15 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (113 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (196 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (187 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (63 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (947 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (543 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (54 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (181 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (69 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (137 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (184 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (19) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (137 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (111 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 24822000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200, 491 / 4000, 27 / 200],
        ds := [27 / 500000, 1427 / 2500000, 9777 / 5000000, 26073 / 10000000, 8691 / 2500000, 46353 / 10000000, 12361 / 2000000, 82407 / 10000000, 27469 / 2500000, 73251 / 5000000, 24417 / 1250000],
        B' := 24303 / 50,
        cert := { m := 972, r := 3 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (69 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (33 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (113 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (291 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (92 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (233 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (61 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (91 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (499 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (161 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (813 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (74 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (251 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (15 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (103 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (133 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (503 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (52 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (88 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (263 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (147 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (213 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (88 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (149 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (23 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (133 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (55 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (83 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (24) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 697850000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200, 491 / 4000, 23 / 160],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 14501 / 5000000, 3867 / 1000000, 1289 / 250000, 68747 / 10000000, 91663 / 10000000, 61109 / 5000000, 81479 / 5000000, 223837 / 10000000],
        B' := 92789 / 200,
        cert := { m := 927, r := 89 / 100, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (5 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (79 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (107 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (147 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (17 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (98 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (23 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((11, 3), .pdd (53 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 4), .pdd (397 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((11, 5), .pdd (139) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 43971000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200, 491 / 4000, 23 / 160],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14501 / 5000000, 3867 / 1000000, 1289 / 250000, 68747 / 10000000, 91663 / 10000000, 61109 / 5000000, 81479 / 5000000, 223837 / 10000000],
        B' := 11392 / 25,
        cert := { m := 911, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (373 / 500) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((1, 14), .pdd (851 / 1000) { m := 927, r := 0, t := 1 } 464 0 0 1),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i8_r4_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w8_1 chain_16_P_i8_r4 = true := by
  decide +kernel

def chain_16_P_i8_r5 : WIntervalChainRat := {
  r := 5,
  X := 43417600 / 14379,
  Dcell := 4240,
  W_lo := 17 / 4,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
    B' := 110043 / 200,
    cert := { m := 1100, r := 43 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1064400000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 17 / 1000, 29 / 1000, 73 / 2000, 19 / 400, 59 / 1000, 19 / 250, 77 / 1000, 199 / 2000],
        ds := [27 / 500000, 1919 / 10000000, 4549 / 5000000, 8139 / 5000000, 4341 / 2000000, 28941 / 10000000, 38589 / 10000000, 51453 / 10000000, 17151 / 2500000, 79417 / 5000000],
        B' := 10371 / 20,
        cert := { m := 1037, r := 1 / 10, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (153 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (201 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (227 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (311 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (247 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (97 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (141 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (42 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (31 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (126 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (793 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (33 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (609 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (99 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (103 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (19 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (213 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (653 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (147 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (131 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (401 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 20329000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 1 / 25, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 203 / 2000, 491 / 4000],
        ds := [27 / 500000, 1427 / 2500000, 5209 / 2500000, 13891 / 5000000, 37043 / 10000000, 49391 / 10000000, 13171 / 2000000, 87807 / 10000000, 117077 / 10000000, 190593 / 10000000],
        B' := 95217 / 200,
        cert := { m := 952, r := 17 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (29 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (173 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (37 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (233 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (57 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (217 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (99 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 7), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (83 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (463 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (643 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (423 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (263 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (453 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (137 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (191 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (133 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (253 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (218 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (66 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (92 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (87 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (921 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (159 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (24) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (273 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (41 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (87 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (299 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 4), .pdd (383 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 5), .pdd (23 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((10, 6), .pdd (122 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 100670000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200, 491 / 4000],
        ds := [2889 / 10000000, 6959 / 5000000, 2101 / 1000000, 14501 / 5000000, 3867 / 1000000, 1289 / 250000, 68747 / 10000000, 91663 / 10000000, 61109 / 5000000, 81479 / 5000000],
        B' := 90933 / 200,
        cert := { m := 909, r := 33 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (7 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 15), .pdd (153 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (257 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (289 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (469 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (138 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (317 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (963 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (109 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (129 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((9, 4), .pdd (101) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (144) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (186) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (225) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i8_r5_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w8_1 chain_16_P_i8_r5 = true := by
  decide +kernel

def chain_16_P_i8_r6 : WIntervalChainRat := {
  r := 6,
  X := 3759564800 / 36073,
  Dcell := 73429,
  W_lo := 17 / 4,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000],
    B' := 54227 / 100,
    cert := { m := 1084, r := 27 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 197750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 21 / 1000, 63 / 2000, 93 / 2000, 59 / 1000, 17 / 250, 19 / 250, 191 / 2000],
        ds := [27 / 500000, 2349 / 10000000, 3687 / 2500000, 22047 / 10000000, 29519 / 10000000, 39359 / 10000000, 52479 / 10000000, 17493 / 2500000, 33439 / 2500000],
        B' := 98131 / 200,
        cert := { m := 981, r := 31 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (34 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (9 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (23 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (147 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (307 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .pdd (407 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (41 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (269 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (201 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (28 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (87 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (533 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (199 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (46 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (19 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (71 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (58 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (203 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (841 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (157 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (587 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 311990000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 14547 / 5000000, 4849 / 1250000, 51723 / 10000000, 17241 / 2500000, 91953 / 10000000, 24521 / 2000000],
        B' := 91193 / 200,
        cert := { m := 911, r := 93 / 100, t := 6 }
      },
      closures := [
        ((1, 15), .pdd (143 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 11), .pdd (19 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .pdd (11 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (5 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (13 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (199 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (47 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (297 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (379 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (463 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (11) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (243 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (131 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (84 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (41 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (149 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (271 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (173 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (211 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (287 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (193 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (521 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (133 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (349 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (261 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (703 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (949 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 4), .pdd (331 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 5), .pdd (591 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 6), .pdd (442 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((9, 7), .pdd (119) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i8_r6_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w8_1 chain_16_P_i8_r6 = true := by
  decide +kernel

def chain_16_P_i8_r7 : WIntervalChainRat := {
  r := 7,
  X := 18797824000 / 6033,
  Dcell := 1101435,
  W_lo := 17 / 4,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000],
    B' := 26463 / 50,
    cert := { m := 1058, r := 13 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 19520000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 27 / 1000, 3 / 80, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000],
        ds := [27 / 500000, 1427 / 2500000, 10713 / 5000000, 3571 / 1250000, 40751 / 10000000, 10867 / 2000000, 72447 / 10000000, 96597 / 10000000],
        B' := 11521 / 25,
        cert := { m := 921, r := 17 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (36 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (43 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (141 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (47 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .pdd (72 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 8), .pdd (39 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (117 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (163 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (429 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (91 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (76 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (114 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (127 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (209 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (191 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (15 / 4) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (627 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (471 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (131 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (92 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (361 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (121 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (181 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 5), .pdd (133 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 6), .pdd (669 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 7), .pdd (131 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((8, 8), .pdd (22) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 3767600000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 417 / 80000, 69501 / 10000000, 92669 / 10000000],
        B' := 2197 / 5,
        cert := { m := 878, r := 4 / 5, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (239 / 250) { m := 921, r := 0, t := 1 } 461 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (197 / 100) { m := 921, r := 0, t := 1 } 461 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (83 / 25) { m := 921, r := 0, t := 1 } 461 0 0 1),
        ((3, 10), .pdd (409 / 100) { m := 921, r := 0, t := 1 } 461 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (299 / 50) { m := 921, r := 0, t := 1 } 461 0 0 1),
        ((4, 9), .pdd (773 / 100) { m := 921, r := 0, t := 1 } 461 0 0 1),
        ((4, 10), .pdd (238 / 25) { m := 921, r := 0, t := 1 } 461 0 0 1),
        ((4, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i8_r7_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w8_1 chain_16_P_i8_r7 = true := by
  decide +kernel

def chain_16_P_i8_r8 : WIntervalChainRat := {
  r := 8,
  X := 2781518336000 / 18161,
  Dcell := 27163265,
  W_lo := 17 / 4,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000],
    B' := 10331 / 20,
    cert := { m := 1033, r := 1 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 1999500000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 1000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000],
        ds := [27 / 500000, 5509 / 5000000, 11301 / 5000000, 3767 / 1250000, 20091 / 5000000, 53577 / 10000000, 71437 / 10000000],
        B' := 4491 / 10,
        cert := { m := 898, r := 1 / 5, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (159 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (187 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (89 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (231 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (287 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (69 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (301 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (207 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (537 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (167 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (89 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (133 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (183 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (119 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((6, 6), .pdd (271 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (917 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (137 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (189 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (49 / 2) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 6), .pdd (52 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 7), .pdd (177 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 8), .pdd (132 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((7, 9), .pdd (363 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    }
  ]
}

theorem chain_16_P_i8_r8_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w8_1 chain_16_P_i8_r8 = true := by
  decide +kernel

def chain_16_P_i8_r9 : WIntervalChainRat := {
  r := 9,
  X := 787320000000000 / 2171,
  Dcell := 38443359375,
  W_lo := 17 / 4,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000],
    B' := 106257 / 200,
    cert := { m := 1062, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 7538000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 7 / 500, 29 / 1000, 41 / 1000, 103 / 2000, 63 / 1000],
        ds := [27 / 500000, 3649 / 5000000, 11641 / 5000000, 31043 / 10000000, 41391 / 10000000, 13797 / 2500000],
        B' := 18963 / 40,
        cert := { m := 948, r := 3 / 20, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (133 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 13), .pdd (8 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 14), .pdd (189 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (167 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .pdd (43 / 20) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 12), .pdd (267 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((4, 8), .pdd (93 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 9), .pdd (27 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 10), .pdd (183 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 11), .pdd (471 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((4, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((5, 7), .pdd (257 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 8), .pdd (103 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 9), .pdd (597 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 10), .pdd (809 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((5, 11), .pdd (52 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 6), .pdd (143 / 50) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 7), .pdd (53 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 8), .pdd (849 / 100) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 9), .pdd (123 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((6, 10), .pdd (167 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1)
      ]
    },
    {
      lamPrev := 5908700000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6583 / 1250000],
        B' := 91087 / 200,
        cert := { m := 910, r := 87 / 100, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (21 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((1, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 11), .pdd (126 / 25) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((2, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 919, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 9), .pdd (107 / 10) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 10), .pdd (58 / 5) { m := 944, r := 0, t := 1 } 472 0 0 1),
        ((3, 11), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 919, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 919, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_P_i8_r9_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_P facsBase16
      B_tgt_sixteen_W_P (some B_mid4_sixteen_W_P) caps_16_w8_1 chain_16_P_i8_r9 = true := by
  decide +kernel

private def Wlo_16_P (iv : Fin 9) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | 1 => 25 / 16
  | 2 => 31 / 16
  | 3 => 17 / 8
  | 4 => 19 / 8
  | 5 => 41 / 16
  | 6 => 45 / 16
  | 7 => 53 / 16
  | _ => 17 / 4

private def Whi_16_P (iv : Fin 9) : ℚ :=
  match iv.1 with
  | 0 => 25 / 16
  | 1 => 31 / 16
  | 2 => 17 / 8
  | 3 => 19 / 8
  | 4 => 41 / 16
  | 5 => 45 / 16
  | 6 => 53 / 16
  | 7 => 17 / 4
  | _ => 8

private def capsOf_16_P (iv : Fin 9) : List ℚ :=
  match iv.1 with
  | 0 => caps_16_w25_16
  | 1 => caps_16_w31_16
  | 2 => caps_16_w17_8
  | 3 => caps_16_w19_8
  | 4 => caps_16_w41_16
  | 5 => caps_16_w45_16
  | 6 => caps_16_w53_16
  | 7 => caps_16_w17_4
  | _ => caps_16_w8_1

private def chainOf_16_P (iv : Fin 9) (c : Fin 6) : WIntervalChainRat :=
  match iv.1, c.1 with
  | 0, 0 => chain_16_P_i0_r4
  | 0, 1 => chain_16_P_i0_r5
  | 0, 2 => chain_16_P_i0_r6
  | 0, 3 => chain_16_P_i0_r7
  | 0, 4 => chain_16_P_i0_r8
  | 0, _ => chain_16_P_i0_r9
  | 1, 0 => chain_16_P_i1_r4
  | 1, 1 => chain_16_P_i1_r5
  | 1, 2 => chain_16_P_i1_r6
  | 1, 3 => chain_16_P_i1_r7
  | 1, 4 => chain_16_P_i1_r8
  | 1, _ => chain_16_P_i1_r9
  | 2, 0 => chain_16_P_i2_r4
  | 2, 1 => chain_16_P_i2_r5
  | 2, 2 => chain_16_P_i2_r6
  | 2, 3 => chain_16_P_i2_r7
  | 2, 4 => chain_16_P_i2_r8
  | 2, _ => chain_16_P_i2_r9
  | 3, 0 => chain_16_P_i3_r4
  | 3, 1 => chain_16_P_i3_r5
  | 3, 2 => chain_16_P_i3_r6
  | 3, 3 => chain_16_P_i3_r7
  | 3, 4 => chain_16_P_i3_r8
  | 3, _ => chain_16_P_i3_r9
  | 4, 0 => chain_16_P_i4_r4
  | 4, 1 => chain_16_P_i4_r5
  | 4, 2 => chain_16_P_i4_r6
  | 4, 3 => chain_16_P_i4_r7
  | 4, 4 => chain_16_P_i4_r8
  | 4, _ => chain_16_P_i4_r9
  | 5, 0 => chain_16_P_i5_r4
  | 5, 1 => chain_16_P_i5_r5
  | 5, 2 => chain_16_P_i5_r6
  | 5, 3 => chain_16_P_i5_r7
  | 5, 4 => chain_16_P_i5_r8
  | 5, _ => chain_16_P_i5_r9
  | 6, 0 => chain_16_P_i6_r4
  | 6, 1 => chain_16_P_i6_r5
  | 6, 2 => chain_16_P_i6_r6
  | 6, 3 => chain_16_P_i6_r7
  | 6, 4 => chain_16_P_i6_r8
  | 6, _ => chain_16_P_i6_r9
  | 7, 0 => chain_16_P_i7_r4
  | 7, 1 => chain_16_P_i7_r5
  | 7, 2 => chain_16_P_i7_r6
  | 7, 3 => chain_16_P_i7_r7
  | 7, 4 => chain_16_P_i7_r8
  | 7, _ => chain_16_P_i7_r9
  | _, 0 => chain_16_P_i8_r4
  | _, 1 => chain_16_P_i8_r5
  | _, 2 => chain_16_P_i8_r6
  | _, 3 => chain_16_P_i8_r7
  | _, 4 => chain_16_P_i8_r8
  | _, _ => chain_16_P_i8_r9

private def ivList_16_P : List (Fin 9) := List.finRange 9

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = 16` (`k = 17`):**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_sixteen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_sixteen_W_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 16 ((1 : ℝ) / (16 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_sixteen_W_P primes_sixteen_W_P
    460 0 0 1 modulus_sixteen_W_P primes_sixteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_sixteen_W_P.toFinset, q) = NQ_sixteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_sixteen_W_P_eq.symm)
  have hlog_ge : (B_tgt_sixteen_W_P : ℝ) ≤ Real.log ((12252240 * NQ_sixteen_W_P : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      12252240 * NQ_sixteen_W_P ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_16_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 16) (M := 2048)
    (by omega) hprev
    (D := 12252240) (N_Q := NQ_sixteen_W_P) (Q := primes_sixteen_W_P.toFinset) (facs := facsBase16)
    (tab := GcdShiftGen.dmaxTable 16) (Mn := StagedCells.sharpM_16)
    (B_tgt := B_tgt_sixteen_W_P) (B_prior := (some B_mid4_sixteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_16_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_sixteen_W_P_m4 hprev hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_16_ok sharpM_16_bound_staged
    ivList_16_P Wlo_16_P Whi_16_P capsOf_16_P (fun _ => Fin 6) chainOf_16_P
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (25 / 16 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_16_P], by norm_num [Wlo_16_P]; linarith, by norm_num [Whi_16_P]; linarith⟩
    · push Not at h0
      by_cases h1 : w ≤ (31 / 16 : ℝ)
      · exact ⟨⟨1, by omega⟩, by simp [ivList_16_P], by norm_num [Wlo_16_P]; linarith, by norm_num [Whi_16_P]; linarith⟩
      · push Not at h1
        by_cases h2 : w ≤ (17 / 8 : ℝ)
        · exact ⟨⟨2, by omega⟩, by simp [ivList_16_P], by norm_num [Wlo_16_P]; linarith, by norm_num [Whi_16_P]; linarith⟩
        · push Not at h2
          by_cases h3 : w ≤ (19 / 8 : ℝ)
          · exact ⟨⟨3, by omega⟩, by simp [ivList_16_P], by norm_num [Wlo_16_P]; linarith, by norm_num [Whi_16_P]; linarith⟩
          · push Not at h3
            by_cases h4 : w ≤ (41 / 16 : ℝ)
            · exact ⟨⟨4, by omega⟩, by simp [ivList_16_P], by norm_num [Wlo_16_P]; linarith, by norm_num [Whi_16_P]; linarith⟩
            · push Not at h4
              by_cases h5 : w ≤ (45 / 16 : ℝ)
              · exact ⟨⟨5, by omega⟩, by simp [ivList_16_P], by norm_num [Wlo_16_P]; linarith, by norm_num [Whi_16_P]; linarith⟩
              · push Not at h5
                by_cases h6 : w ≤ (53 / 16 : ℝ)
                · exact ⟨⟨6, by omega⟩, by simp [ivList_16_P], by norm_num [Wlo_16_P]; linarith, by norm_num [Whi_16_P]; linarith⟩
                · push Not at h6
                  by_cases h7 : w ≤ (17 / 4 : ℝ)
                  · exact ⟨⟨7, by omega⟩, by simp [ivList_16_P], by norm_num [Wlo_16_P]; linarith, by norm_num [Whi_16_P]; linarith⟩
                  · push Not at h7
                    exact ⟨⟨8, by omega⟩, by simp [ivList_16_P], by norm_num [Wlo_16_P]; linarith, by norm_num [Whi_16_P]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk <;> interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 16 := by
      have h := LonelyRunner.rieszDelta_sixteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 16) (r_hi := 9) (by omega) hδ
      scCap16 38443359375 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap16 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap16 r a ≤ (chainOf_16_P iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap16 4 a ≤ 283 := scCap16_P_rowCap_4 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap16 5 a ≤ 4240 := scCap16_P_rowCap_5 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap16 6 a ≤ 73429 := scCap16_P_rowCap_6 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap16 7 a ≤ 1101435 := scCap16_P_rowCap_7 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap16 8 a ≤ 27163265 := scCap16_P_rowCap_8 a hra ha_le
          interval_cases ivk <;> exact hrow
        · have hrow : scCap16 9 a ≤ 38443359375 := scCap16_P_rowCap_9 a hra ha_le
          interval_cases ivk <;> exact hrow
      have hr_eq : (chainOf_16_P iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> interval_cases ivk <;> rfl
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 16) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_16_P iv ⟨5, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      have hDc_eq : (chainOf_16_P iv ⟨5, by omega⟩).Dcell = 38443359375 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_16_P ⟨0, hiv⟩ ⟨0, hck⟩ = chain_16_P_i0_r4 from rfl]; dsimp only [chain_16_P_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2009 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨0, hiv⟩ ⟨1, hck⟩ = chain_16_P_i0_r5 from rfl]; dsimp only [chain_16_P_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (3127 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨0, hiv⟩ ⟨2, hck⟩ = chain_16_P_i0_r6 from rfl]; dsimp only [chain_16_P_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1211 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨0, hiv⟩ ⟨3, hck⟩ = chain_16_P_i0_r7 from rfl]; dsimp only [chain_16_P_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (373 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨0, hiv⟩ ⟨4, hck⟩ = chain_16_P_i0_r8 from rfl]; dsimp only [chain_16_P_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (1427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨0, hiv⟩ ⟨5, hck⟩ = chain_16_P_i0_r9 from rfl]; dsimp only [chain_16_P_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (2171 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_16_P ⟨1, hiv⟩ ⟨0, hck⟩ = chain_16_P_i1_r4 from rfl]; dsimp only [chain_16_P_i1_r4]
        exact MultiRankShapeCert.schurW (by omega) (40629 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_16_r4_w25_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨1, hiv⟩ ⟨1, hck⟩ = chain_16_P_i1_r5 from rfl]; dsimp only [chain_16_P_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (3127 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨1, hiv⟩ ⟨2, hck⟩ = chain_16_P_i1_r6 from rfl]; dsimp only [chain_16_P_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (1211 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨1, hiv⟩ ⟨3, hck⟩ = chain_16_P_i1_r7 from rfl]; dsimp only [chain_16_P_i1_r7]
        exact MultiRankShapeCert.schurW (by omega) (373 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨1, hiv⟩ ⟨4, hck⟩ = chain_16_P_i1_r8 from rfl]; dsimp only [chain_16_P_i1_r8]
        exact MultiRankShapeCert.schurW (by omega) (1427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨1, hiv⟩ ⟨5, hck⟩ = chain_16_P_i1_r9 from rfl]; dsimp only [chain_16_P_i1_r9]
        exact MultiRankShapeCert.schurW (by omega) (2171 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_16_P ⟨2, hiv⟩ ⟨0, hck⟩ = chain_16_P_i2_r4 from rfl]; dsimp only [chain_16_P_i2_r4]
        exact MultiRankShapeCert.schurW (by omega) (10271 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_16_r4_w31_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨2, hiv⟩ ⟨1, hck⟩ = chain_16_P_i2_r5 from rfl]; dsimp only [chain_16_P_i2_r5]
        exact MultiRankShapeCert.schurW (by omega) (32501 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_16_r5_w31_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨2, hiv⟩ ⟨2, hck⟩ = chain_16_P_i2_r6 from rfl]; dsimp only [chain_16_P_i2_r6]
        exact MultiRankShapeCert.schurW (by omega) (1211 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨2, hiv⟩ ⟨3, hck⟩ = chain_16_P_i2_r7 from rfl]; dsimp only [chain_16_P_i2_r7]
        exact MultiRankShapeCert.schurW (by omega) (373 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨2, hiv⟩ ⟨4, hck⟩ = chain_16_P_i2_r8 from rfl]; dsimp only [chain_16_P_i2_r8]
        exact MultiRankShapeCert.schurW (by omega) (1427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨2, hiv⟩ ⟨5, hck⟩ = chain_16_P_i2_r9 from rfl]; dsimp only [chain_16_P_i2_r9]
        exact MultiRankShapeCert.schurW (by omega) (2171 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_16_P ⟨3, hiv⟩ ⟨0, hck⟩ = chain_16_P_i3_r4 from rfl]; dsimp only [chain_16_P_i3_r4]
        exact MultiRankShapeCert.schurW (by omega) (56921 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_16_r4_w17_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨3, hiv⟩ ⟨1, hck⟩ = chain_16_P_i3_r5 from rfl]; dsimp only [chain_16_P_i3_r5]
        exact MultiRankShapeCert.schurW (by omega) (9006 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_16_r5_w17_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨3, hiv⟩ ⟨2, hck⟩ = chain_16_P_i3_r6 from rfl]; dsimp only [chain_16_P_i3_r6]
        exact MultiRankShapeCert.schurW (by omega) (1211 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨3, hiv⟩ ⟨3, hck⟩ = chain_16_P_i3_r7 from rfl]; dsimp only [chain_16_P_i3_r7]
        exact MultiRankShapeCert.schurW (by omega) (373 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨3, hiv⟩ ⟨4, hck⟩ = chain_16_P_i3_r8 from rfl]; dsimp only [chain_16_P_i3_r8]
        exact MultiRankShapeCert.schurW (by omega) (1427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨3, hiv⟩ ⟨5, hck⟩ = chain_16_P_i3_r9 from rfl]; dsimp only [chain_16_P_i3_r9]
        exact MultiRankShapeCert.schurW (by omega) (2171 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_16_P ⟨4, hiv⟩ ⟨0, hck⟩ = chain_16_P_i4_r4 from rfl]; dsimp only [chain_16_P_i4_r4]
        exact MultiRankShapeCert.directW (by omega) (33173 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r4_w19_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨4, hiv⟩ ⟨1, hck⟩ = chain_16_P_i4_r5 from rfl]; dsimp only [chain_16_P_i4_r5]
        exact MultiRankShapeCert.schurW (by omega) (10206 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_16_r5_w19_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨4, hiv⟩ ⟨2, hck⟩ = chain_16_P_i4_r6 from rfl]; dsimp only [chain_16_P_i4_r6]
        exact MultiRankShapeCert.schurW (by omega) (6459 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_16_r6_w19_8 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨4, hiv⟩ ⟨3, hck⟩ = chain_16_P_i4_r7 from rfl]; dsimp only [chain_16_P_i4_r7]
        exact MultiRankShapeCert.schurW (by omega) (373 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨4, hiv⟩ ⟨4, hck⟩ = chain_16_P_i4_r8 from rfl]; dsimp only [chain_16_P_i4_r8]
        exact MultiRankShapeCert.schurW (by omega) (1427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨4, hiv⟩ ⟨5, hck⟩ = chain_16_P_i4_r9 from rfl]; dsimp only [chain_16_P_i4_r9]
        exact MultiRankShapeCert.schurW (by omega) (2171 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_16_P ⟨5, hiv⟩ ⟨0, hck⟩ = chain_16_P_i5_r4 from rfl]; dsimp only [chain_16_P_i5_r4]
        exact MultiRankShapeCert.directW (by omega) (78179 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r4_w41_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨5, hiv⟩ ⟨1, hck⟩ = chain_16_P_i5_r5 from rfl]; dsimp only [chain_16_P_i5_r5]
        exact MultiRankShapeCert.schurW (by omega) (42043 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_16_r5_w39_16 u' hu0 hu (le_trans (by push_cast; norm_num : ((39 / 16 : ℚ) : ℝ) ≤ ((41 / 16 : ℚ) : ℝ)) hW)
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨5, hiv⟩ ⟨2, hck⟩ = chain_16_P_i5_r6 from rfl]; dsimp only [chain_16_P_i5_r6]
        exact MultiRankShapeCert.schurW (by omega) (26607 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.schurWJensen_16_r6_w39_16 u' hu0 hu (le_trans (by push_cast; norm_num : ((39 / 16 : ℚ) : ℝ) ≤ ((41 / 16 : ℚ) : ℝ)) hW)
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨5, hiv⟩ ⟨3, hck⟩ = chain_16_P_i5_r7 from rfl]; dsimp only [chain_16_P_i5_r7]
        exact MultiRankShapeCert.schurW (by omega) (373 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨5, hiv⟩ ⟨4, hck⟩ = chain_16_P_i5_r8 from rfl]; dsimp only [chain_16_P_i5_r8]
        exact MultiRankShapeCert.schurW (by omega) (1427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨5, hiv⟩ ⟨5, hck⟩ = chain_16_P_i5_r9 from rfl]; dsimp only [chain_16_P_i5_r9]
        exact MultiRankShapeCert.schurW (by omega) (2171 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_16_P ⟨6, hiv⟩ ⟨0, hck⟩ = chain_16_P_i6_r4 from rfl]; dsimp only [chain_16_P_i6_r4]
        exact MultiRankShapeCert.directW (by omega) (19301 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r4_w45_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨6, hiv⟩ ⟨1, hck⟩ = chain_16_P_i6_r5 from rfl]; dsimp only [chain_16_P_i6_r5]
        exact MultiRankShapeCert.directW (by omega) (2421 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r5_w45_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨6, hiv⟩ ⟨2, hck⟩ = chain_16_P_i6_r6 from rfl]; dsimp only [chain_16_P_i6_r6]
        exact MultiRankShapeCert.directW (by omega) (5457 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r6_w45_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨6, hiv⟩ ⟨3, hck⟩ = chain_16_P_i6_r7 from rfl]; dsimp only [chain_16_P_i6_r7]
        exact MultiRankShapeCert.schurW (by omega) (373 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨6, hiv⟩ ⟨4, hck⟩ = chain_16_P_i6_r8 from rfl]; dsimp only [chain_16_P_i6_r8]
        exact MultiRankShapeCert.schurW (by omega) (1427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨6, hiv⟩ ⟨5, hck⟩ = chain_16_P_i6_r9 from rfl]; dsimp only [chain_16_P_i6_r9]
        exact MultiRankShapeCert.schurW (by omega) (2171 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_16_P ⟨7, hiv⟩ ⟨0, hck⟩ = chain_16_P_i7_r4 from rfl]; dsimp only [chain_16_P_i7_r4]
        exact MultiRankShapeCert.directW (by omega) (14377 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r4_w53_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨7, hiv⟩ ⟨1, hck⟩ = chain_16_P_i7_r5 from rfl]; dsimp only [chain_16_P_i7_r5]
        exact MultiRankShapeCert.directW (by omega) (36067 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r5_w53_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨7, hiv⟩ ⟨2, hck⟩ = chain_16_P_i7_r6 from rfl]; dsimp only [chain_16_P_i7_r6]
        exact MultiRankShapeCert.directW (by omega) (9048 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r6_w53_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨7, hiv⟩ ⟨3, hck⟩ = chain_16_P_i7_r7 from rfl]; dsimp only [chain_16_P_i7_r7]
        exact MultiRankShapeCert.directW (by omega) (10169 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r7_w53_16 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨7, hiv⟩ ⟨4, hck⟩ = chain_16_P_i7_r8 from rfl]; dsimp only [chain_16_P_i7_r8]
        exact MultiRankShapeCert.schurW (by omega) (1427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨7, hiv⟩ ⟨5, hck⟩ = chain_16_P_i7_r9 from rfl]; dsimp only [chain_16_P_i7_r9]
        exact MultiRankShapeCert.schurW (by omega) (2171 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_16_P ⟨8, hiv⟩ ⟨0, hck⟩ = chain_16_P_i8_r4 from rfl]; dsimp only [chain_16_P_i8_r4]
        exact MultiRankShapeCert.directW (by omega) (57319 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r4_w17_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨8, hiv⟩ ⟨1, hck⟩ = chain_16_P_i8_r5 from rfl]; dsimp only [chain_16_P_i8_r5]
        exact MultiRankShapeCert.directW (by omega) (14379 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r5_w17_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨8, hiv⟩ ⟨2, hck⟩ = chain_16_P_i8_r6 from rfl]; dsimp only [chain_16_P_i8_r6]
        exact MultiRankShapeCert.directW (by omega) (36073 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r6_w17_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨8, hiv⟩ ⟨3, hck⟩ = chain_16_P_i8_r7 from rfl]; dsimp only [chain_16_P_i8_r7]
        exact MultiRankShapeCert.directW (by omega) (18099 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r7_w17_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨8, hiv⟩ ⟨4, hck⟩ = chain_16_P_i8_r8 from rfl]; dsimp only [chain_16_P_i8_r8]
        exact MultiRankShapeCert.directW (by omega) (18161 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r8_w17_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_P ⟨8, hiv⟩ ⟨5, hck⟩ = chain_16_P_i8_r9 from rfl]; dsimp only [chain_16_P_i8_r9]
        exact MultiRankShapeCert.schurW (by omega) (2171 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w25_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_16_P, caps_16_w25_16] using hRle) (by simpa [capsOf_16_P, caps_16_w25_16] using hcap_ne) s hs
      simpa [Whi_16_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w31_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_16_P, caps_16_w31_16] using hRle) (by simpa [capsOf_16_P, caps_16_w31_16] using hcap_ne) s hs
      simpa [Whi_16_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w17_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_16_P, caps_16_w17_8] using hRle) (by simpa [capsOf_16_P, caps_16_w17_8] using hcap_ne) s hs
      simpa [Whi_16_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w19_8_ok j hj1 hjle R hR0
        (by simpa [capsOf_16_P, caps_16_w19_8] using hRle) (by simpa [capsOf_16_P, caps_16_w19_8] using hcap_ne) s hs
      simpa [Whi_16_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w41_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_16_P, caps_16_w41_16] using hRle) (by simpa [capsOf_16_P, caps_16_w41_16] using hcap_ne) s hs
      simpa [Whi_16_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w45_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_16_P, caps_16_w45_16] using hRle) (by simpa [capsOf_16_P, caps_16_w45_16] using hcap_ne) s hs
      simpa [Whi_16_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w53_16_ok j hj1 hjle R hR0
        (by simpa [capsOf_16_P, caps_16_w53_16] using hRle) (by simpa [capsOf_16_P, caps_16_w53_16] using hcap_ne) s hs
      simpa [Whi_16_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w17_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_16_P, caps_16_w17_4] using hRle) (by simpa [capsOf_16_P, caps_16_w17_4] using hcap_ne) s hs
      simpa [Whi_16_P] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w8_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_16_P, caps_16_w8_1] using hRle) (by simpa [capsOf_16_P, caps_16_w8_1] using hcap_ne) s hs
      simpa [Whi_16_P] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_16_P_i0_r4_ok
      · exact chain_16_P_i0_r5_ok
      · exact chain_16_P_i0_r6_ok
      · exact chain_16_P_i0_r7_ok
      · exact chain_16_P_i0_r8_ok
      · exact chain_16_P_i0_r9_ok
    · interval_cases ck
      · exact chain_16_P_i1_r4_ok
      · exact chain_16_P_i1_r5_ok
      · exact chain_16_P_i1_r6_ok
      · exact chain_16_P_i1_r7_ok
      · exact chain_16_P_i1_r8_ok
      · exact chain_16_P_i1_r9_ok
    · interval_cases ck
      · exact chain_16_P_i2_r4_ok
      · exact chain_16_P_i2_r5_ok
      · exact chain_16_P_i2_r6_ok
      · exact chain_16_P_i2_r7_ok
      · exact chain_16_P_i2_r8_ok
      · exact chain_16_P_i2_r9_ok
    · interval_cases ck
      · exact chain_16_P_i3_r4_ok
      · exact chain_16_P_i3_r5_ok
      · exact chain_16_P_i3_r6_ok
      · exact chain_16_P_i3_r7_ok
      · exact chain_16_P_i3_r8_ok
      · exact chain_16_P_i3_r9_ok
    · interval_cases ck
      · exact chain_16_P_i4_r4_ok
      · exact chain_16_P_i4_r5_ok
      · exact chain_16_P_i4_r6_ok
      · exact chain_16_P_i4_r7_ok
      · exact chain_16_P_i4_r8_ok
      · exact chain_16_P_i4_r9_ok
    · interval_cases ck
      · exact chain_16_P_i5_r4_ok
      · exact chain_16_P_i5_r5_ok
      · exact chain_16_P_i5_r6_ok
      · exact chain_16_P_i5_r7_ok
      · exact chain_16_P_i5_r8_ok
      · exact chain_16_P_i5_r9_ok
    · interval_cases ck
      · exact chain_16_P_i6_r4_ok
      · exact chain_16_P_i6_r5_ok
      · exact chain_16_P_i6_r6_ok
      · exact chain_16_P_i6_r7_ok
      · exact chain_16_P_i6_r8_ok
      · exact chain_16_P_i6_r9_ok
    · interval_cases ck
      · exact chain_16_P_i7_r4_ok
      · exact chain_16_P_i7_r5_ok
      · exact chain_16_P_i7_r6_ok
      · exact chain_16_P_i7_r7_ok
      · exact chain_16_P_i7_r8_ok
      · exact chain_16_P_i7_r9_ok
    · interval_cases ck
      · exact chain_16_P_i8_r4_ok
      · exact chain_16_P_i8_r5_ok
      · exact chain_16_P_i8_r6_ok
      · exact chain_16_P_i8_r7_ok
      · exact chain_16_P_i8_r8_ok
      · exact chain_16_P_i8_r9_ok

/-! ## §4  Track `G` (`GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16`, `85` primes, `B_tgt = 456.5000`) -/

/-- Combined Track `G` relation-rank partition for `n = 16` (`k = 17`):
merges `GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16` (for cells present in `GenumCapsLow.genumCaps16`,
automatically eliminating `maxg = 0` cells) with `RelationCaps*.rankR_det_le_scCap16` (for all other cells),
plus sharp odd-weight Hadamard overflow `≤ (15) ^ 9` for `R > 9`. -/
private def effCapG_16 (r a : ℕ) : ℕ :=
  match GenumCaps.cellMaxg? GenumCapsLow.genumCaps16 r a with
  | some m => min (scCap16 r a) m
  | none => scCap16 r a

private theorem exists_dual_basis_genum_16
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16)
    {v : Fin 16 → ℕ} (hv : IsCounterexample v) :
    (∃ (r a : ℕ) (h : Fin r → Fin 16 → ℤ),
      4 ≤ r ∧ r ≤ 9 ∧ r + 1 ≤ a ∧ a ≤ 16 ∧ 0 < effCapG_16 r a ∧
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r, ∑ s : Fin 16, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (effCapG_16 r a : ℝ)) ∨
    (∃ (h : Fin 9 → Fin 16 → ℤ),
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin 9, ∑ s : Fin 16, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ ((38443359375 : ℕ) : ℝ)) := by
  classical
  have hv_inj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hδ_lo : (14 : ℝ) / 3 ≤ rieszDelta 16 := by
    have h := LonelyRunner.rieszDelta_sixteen_ge; push_cast at h; linarith
  have hδ_pos : 0 < rieszDelta 16 := by linarith
  obtain ⟨R, h_raw, _, hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ := exists_greedy_odd_basis v
  have hriesz_orig := riesz_odd_sub_even_gt_delta (by omega : 2 ≤ 16) hv.1 hv.2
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
        (rieszDelta 16 + (l1Weight h : ℝ)) / (2 : ℝ) ^ l1Weight h :=
      Finset.sum_nonneg fun h _ => div_nonneg (by positivity) (by positivity)
    linarith
  let U : Submodule ℚ (Fin 16 → ℚ) := Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k))
  let S : Finset (Fin 16) := Finset.univ.filter fun s : Fin 16 => ∃ k : Fin R, h_raw k s ≠ 0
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
      let emb : Fin S.card ↪o Fin 16 := S.orderEmbOfFin rfl
      let v_sub : Fin S.card → ℕ := fun i => v (emb i)
      let h_sub : Fin R → Fin S.card → ℤ := fun k i => h_raw k (emb i)
      have hraw_zero_out : ∀ (k : Fin R) (s : Fin 16), s ∉ S → h_raw k s = 0 := by
        intro k s hs; by_contra hne; exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨k, hne⟩⟩)
      have hspan_zero_out : ∀ {x : Fin 16 → ℤ}, vecQ x ∈ U → ∀ s ∉ S, x s = 0 := by
        intro x hx s hs
        have hq : vecQ x s = 0 := by
          refine Submodule.span_induction (p := fun y _ => y s = 0) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨k, rfl⟩; simp [vecQ, hraw_zero_out k s hs]
          · simp
          · intro y₁ y₂ _ _ h1 h2; simp [h1, h2]
          · intro c y _ hy; simp [hy]
        exact Int.cast_eq_zero.mp hq
      have hO_zero_out : ∀ {x : Fin 16 → ℤ},
          x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) → ∀ s ∉ S, x s = 0 :=
        fun hx => hspan_zero_out (hh_span _ hx)
      have hext_restrict : ∀ {x : Fin 16 → ℤ}, (∀ s ∉ S, x s = 0) →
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
      have ha_le : S.card ≤ 16 := (Finset.card_le_univ S).trans (by simp)
      -- First obtain `scCap` bound via support restriction
      have hodd_sum_eq :
          ∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 16 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
          ∑ y ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 16 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y := by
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
            (rieszDelta 16 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y ≤
          ∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
            (rieszDelta 16 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
        let imgE := ((ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))).image (extendFromSupport S rfl)
        have hsubE : imgE ⊆ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨hext_mem_ter.mp hy.1, ?_, by rw [extendFromSupport_l1Weight]; exact hy.2.2⟩
          intro h0; apply hy.2.1; rw [← hrestrict_ext y, h0]; rfl
        have hEq_img :
            ∑ y ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 16 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y =
            ∑ x ∈ imgE, (rieszDelta 16 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
          rw [Finset.sum_image (fun y₁ _ y₂ _ h => by rw [← hrestrict_ext y₁, ← hrestrict_ext y₂, h])]
          exact Finset.sum_congr rfl fun y _ => by rw [extendFromSupport_l1Weight]
        rw [hEq_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubE fun x _ _ => div_nonneg (by positivity) (by positivity)
      have hriesz_sub :
          rieszDelta 16 <
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
              (rieszDelta 16 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 16 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by linarith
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
      obtain ⟨b_sc, hb_sc_li, hb_sc_v, _, hb_sc_det⟩ := rankR_det_le_scCap16 (by omega) (by omega) hRa ha_le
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
      have hsc_pos : 0 < scCap16 R S.card := by
        have hposR : (0 : ℝ) < (scCap16 R S.card : ℝ) :=
          lt_of_lt_of_le (gramMat_det_pos_of_linearIndependent hb_sc_li) hb_sc_det
        exact_mod_cast hposR
      -- Now combine with `GenumCaps.cellMaxg? GenumCapsLow.genumCaps16 R S.card`!
      cases hopt : GenumCaps.cellMaxg? GenumCapsLow.genumCaps16 R S.card with
      | none =>
        refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
          by omega, hle, hRa, ha_le, by simpa [effCapG_16, hopt] using hsc_pos,
          hext_sc.1, hext_sc.2.1, ?_⟩
        simpa [effCapG_16, hopt] using hext_sc.2.2.2.1.trans_le hb_sc_det
      | some m_g =>
        have hmem := GenumCaps.mem_of_cellMaxg?_eq_some hopt
        have hsupp_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k)))).card = S.card :=
          congrArg Finset.card hS_eq_supp
        obtain ⟨hm_ne0, b_g, hb_g_li, hb_g_v, _, hb_g_det⟩ :=
          hgenum v hv.1 hv_inj hv.2 ⟨R, S.card, m_g⟩ hmem h_raw
            ⟨hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ hsupp_card
        have hm_pos : 0 < m_g := Nat.pos_of_ne_zero hm_ne0
        have heff_pos : 0 < effCapG_16 R S.card := by
          simp only [effCapG_16, hopt]; exact lt_min hsc_pos hm_pos
        by_cases hcmp : scCap16 R S.card ≤ m_g
        · refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
            by omega, hle, hRa, ha_le, heff_pos, hext_sc.1, hext_sc.2.1, ?_⟩
          have hmin : effCapG_16 R S.card = scCap16 R S.card := by
            simp [effCapG_16, hopt, Nat.min_eq_left hcmp]
          rw [hmin]; exact hext_sc.2.2.2.1.trans_le hb_sc_det
        · refine ⟨R, S.card, b_g, by omega, hle, hRa, ha_le, heff_pos, hb_g_li, hb_g_v, ?_⟩
          have hmin : effCapG_16 R S.card = m_g := by
            simp [effCapG_16, hopt, Nat.min_eq_right (Nat.le_of_not_ge hcmp)]
          rw [hmin, ← gramMat_eq_mul_transpose (fun k s => (b_g k s : ℝ))]
          exact hb_g_det
    · right
      let b_tr : Fin 9 → Fin 16 → ℤ := fun k => h_raw ⟨k.1, by omega⟩
      have hb_liQ : LinearIndependent ℚ (fun k : Fin 9 => vecQ (b_tr k)) :=
        hh_li.comp (fun k : Fin 9 => (⟨k.1, by omega⟩ : Fin R))
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      have hb_liR : LinearIndependent ℝ (fun k : Fin 9 => vecR (b_tr k)) :=
        linearIndependent_real_of_rat hb_liQ
      have hb_v : ∀ k : Fin 9, ∑ s : Fin 16, b_tr k s * (v s : ℤ) = 0 :=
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
          have hle_n : l1Weight (b_tr k) ≤ 16 := by
            unfold l1Weight
            calc ∑ s : Fin 16, (b_tr k s).natAbs
                ≤ ∑ _s : Fin 16, 1 := Finset.sum_le_sum fun s _ => by
                    rcases htern s with hs | hs | hs <;> simp [b_tr, hs]
              _ = 16 := by simp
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


private theorem effCapG_16_zero_4 : ∀ a, 5 ≤ a → a ≤ 16 → effCapG_16 4 a = 0 := by
  decide +kernel
private theorem effCapG_16_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 16 → effCapG_16 5 a ≤ 1999 := by
  decide +kernel
private theorem effCapG_16_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 16 → effCapG_16 6 a ≤ 73429 := by
  decide +kernel
private theorem effCapG_16_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 16 → effCapG_16 7 a ≤ 1101435 := by
  decide +kernel
private theorem effCapG_16_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 16 → effCapG_16 8 a ≤ 27163265 := by
  decide +kernel
private theorem effCapG_16_rowCap_9 : ∀ a, 10 ≤ a → a ≤ 16 → effCapG_16 9 a ≤ 38443359375 := by
  decide +kernel

def B_tgt_sixteen_W_G : ℚ := 913 / 2
def primes_sixteen_W_G : List ℕ := [
  19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
  89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 449, 457, 467,
  487, 491, 499, 503, 509
]
def NQ_sixteen_W_G : ℕ := 4990649246045149177569747765935148442027559767725026289112797974103431715323466461975133796441734449484002028875375161468449730315288673516598927831440688783498283653563011383897212797402048459
def modulus_sixteen_W_G : ℕ := 61146632318364218559387166367701263147347748888511276100519387850229030199754788724070213306115276491345869018268026568350198523758192497207014047533490864740729010911530870598240786524841274211298160

theorem primes_sixteen_W_G_primeCert_ok :
    StagedCells.checkPrimeCert 12252240 B_tgt_sixteen_W_G primes_sixteen_W_G
      457 0 0 1 modulus_sixteen_W_G = true := by
  decide +kernel

private theorem mod_sixteen_W_G_eq : 12252240 * NQ_sixteen_W_G = modulus_sixteen_W_G := by
  decide +kernel

def B_mid0_sixteen_W_G : ℚ := 545

def chain_16_G_m0_r0 : WIntervalChainRat := {
  r := 0,
  X := 128 / 165,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
    B' := 29293 / 50,
    cert := { m := 1171, r := 18 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 84082000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 17 / 1000, 9 / 400, 11 / 400, 73 / 2000, 23 / 500, 8 / 153, 9 / 136, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [27 / 500000, 4583 / 10000000, 6111 / 10000000, 2037 / 2500000, 679 / 625000, 481 / 250000, 12827 / 5000000, 17103 / 5000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 14369 / 25,
        cert := { m := 1149, r := 13 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 1090, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1090, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1090, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1090, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 1090, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1090, r := 0, t := 1 }),
        ((5, 10), .pdd (1700000) { m := 1171, r := 7 / 10, t := 2 } 586 1 1 10),
        ((5, 11), .dmax { m := 1090, r := 0, t := 1 }),
        ((6, 9), .pdd (11500000) { m := 1171, r := 0, t := 1 } 586 0 0 1),
        ((6, 10), .pdd (3690000) { m := 1171, r := 0, t := 1 } 586 0 0 1),
        ((7, 8), .pdd (103000000) { m := 1171, r := 0, t := 1 } 586 1 1 10),
        ((7, 9), .pdd (23900000) { m := 1171, r := 0, t := 1 } 586 0 0 1)
      ]
    },
    {
      lamPrev := 20991000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 1 / 80, 9 / 500, 9 / 400, 29 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 9 / 136, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 463 / 1000000, 3087 / 5000000, 1029 / 1250000, 3347 / 2500000, 307 / 156250, 29643 / 10000000, 1581 / 400000, 527 / 100000, 53641 / 5000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 56569 / 100,
        cert := { m := 1131, r := 19 / 50, t := 4 }
      },
      closures := [
        ((1, 15), .dmax { m := 1090, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 1090, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1090, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1090, r := 0, t := 1 }),
        ((5, 10), .pdd (696000) { m := 1149, r := 0, t := 1 } 575 0 0 1),
        ((5, 11), .dmax { m := 1090, r := 0, t := 1 }),
        ((7, 8), .pdd (35900000) { m := 1149, r := 0, t := 1 } 575 0 0 1),
        ((7, 9), .pdd (9430000) { m := 1149, r := 0, t := 1 } 575 0 0 1),
        ((8, 7), .pdd (379000000) { m := 1149, r := 0, t := 1 } 575 0 0 1),
        ((8, 8), .pdd (63500000) { m := 1149, r := 0, t := 1 } 575 0 0 1)
      ]
    },
    {
      lamPrev := 6756800000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 27 / 2000, 9 / 400, 9 / 400, 63 / 2000, 21 / 500, 19 / 400, 59 / 1000, 137 / 2000, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 463 / 1000000, 3087 / 5000000, 1029 / 1250000, 681 / 400000, 227 / 100000, 30267 / 10000000, 8351 / 2000000, 27837 / 5000000, 47383 / 5000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 14064 / 25,
        cert := { m := 1125, r := 3 / 25, t := 2 }
      },
      closures := [
        ((2, 12), .dmax { m := 1090, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1090, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1090, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 1090, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1090, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1090, r := 0, t := 1 }),
        ((5, 9), .pdd (813000) { m := 1131, r := 3 / 10, t := 2 } 566 2 155 1000),
        ((5, 10), .pdd (313000) { m := 1131, r := 0, t := 1 } 566 0 0 1),
        ((5, 11), .dmax { m := 1090, r := 0, t := 1 }),
        ((6, 8), .pdd (5690000) { m := 1131, r := 3 / 10, t := 2 } 566 2 15 100),
        ((6, 9), .pdd (1660000) { m := 1131, r := 0, t := 1 } 566 0 0 1),
        ((6, 10), .pdd (640000) { m := 1131, r := 0, t := 1 } 566 0 0 1),
        ((7, 7), .pdd (76100000) { m := 1131, r := 3 / 10, t := 2 } 566 1 31 100),
        ((7, 8), .pdd (14700000) { m := 1131, r := 0, t := 1 } 566 0 0 1),
        ((7, 9), .pdd (4280000) { m := 1131, r := 0, t := 1 } 566 0 0 1),
        ((9, 6), .pdd (2900000000) { m := 1131, r := 0, t := 1 } 566 1 3 10),
        ((9, 7), .pdd (287000000) { m := 1131, r := 0, t := 1 } 566 0 0 1)
      ]
    },
    {
      lamPrev := 4568900000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 31 / 2000, 9 / 400, 9 / 400, 17 / 500, 9 / 200, 51 / 1000, 59 / 1000, 147 / 2000, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 463 / 1000000, 3087 / 5000000, 1029 / 1250000, 3671 / 2000000, 12237 / 5000000, 32633 / 10000000, 43511 / 10000000, 959 / 156250, 16367 / 2000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 28041 / 50,
        cert := { m := 1121, r := 16 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 1090, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1090, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1090, r := 0, t := 1 }),
        ((5, 9), .pdd (552000) { m := 1125, r := 0, t := 1 } 563 2 22 100),
        ((5, 10), .pdd (218000) { m := 1125, r := 0, t := 1 } 563 0 0 1),
        ((5, 11), .dmax { m := 1090, r := 0, t := 1 }),
        ((6, 8), .pdd (3680000) { m := 1125, r := 0, t := 1 } 563 1 4 10),
        ((6, 9), .pdd (1120000) { m := 1125, r := 0, t := 1 } 563 0 0 1),
        ((6, 10), .pdd (442000) { m := 1125, r := 0, t := 1 } 563 0 0 1),
        ((7, 7), .pdd (45500000) { m := 1125, r := 0, t := 1 } 563 1 44 100),
        ((7, 8), .pdd (9220000) { m := 1125, r := 0, t := 1 } 563 0 0 1),
        ((7, 9), .pdd (2790000) { m := 1125, r := 0, t := 1 } 563 0 0 1),
        ((9, 6), .pdd (1550000000) { m := 1125, r := 0, t := 1 } 563 1 44 100),
        ((9, 7), .pdd (164000000) { m := 1125, r := 0, t := 1 } 563 0 0 1)
      ]
    },
    {
      lamPrev := 3675000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 33 / 2000, 9 / 400, 9 / 400, 71 / 2000, 93 / 2000, 53 / 1000, 59 / 1000, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1439 / 10000000, 2287 / 5000000, 6099 / 10000000, 8133 / 10000000, 3671 / 2000000, 12237 / 5000000, 32633 / 10000000, 43511 / 10000000, 959 / 156250, 16367 / 2000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 13993 / 25,
        cert := { m := 1119, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1090, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1090, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 1090, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1090, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1090, r := 0, t := 1 }),
        ((5, 9), .pdd (444000) { m := 1121, r := 3 / 5, t := 2 } 561 1 18 100),
        ((5, 10), .pdd (179000) { m := 1121, r := 0, t := 1 } 561 0 0 1),
        ((5, 11), .dmax { m := 1090, r := 0, t := 1 }),
        ((6, 8), .pdd (2930000) { m := 1121, r := 0, t := 1 } 561 0 0 1),
        ((6, 9), .pdd (904000) { m := 1121, r := 0, t := 1 } 561 0 0 1),
        ((6, 10), .pdd (364000) { m := 1121, r := 0, t := 1 } 561 0 0 1),
        ((7, 7), .pdd (34300000) { m := 1121, r := 3 / 5, t := 2 } 561 1 1 10),
        ((7, 8), .pdd (7140000) { m := 1121, r := 0, t := 1 } 561 0 0 1),
        ((7, 9), .pdd (2210000) { m := 1121, r := 0, t := 1 } 561 0 0 1),
        ((9, 6), .pdd (1110000000) { m := 1121, r := 0, t := 1 } 561 1 1 10),
        ((9, 7), .pdd (122000000) { m := 1121, r := 0, t := 1 } 561 0 0 1)
      ]
    },
    {
      lamPrev := 3202400000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 17 / 1000, 9 / 400, 9 / 400, 73 / 2000, 93 / 2000, 109 / 2000, 59 / 1000, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1689 / 10000000, 4513 / 10000000, 3009 / 5000000, 321 / 400000, 3671 / 2000000, 12237 / 5000000, 32633 / 10000000, 43511 / 10000000, 959 / 156250, 16367 / 2000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 13969 / 25,
        cert := { m := 1117, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1090, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1090, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 1090, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1090, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1090, r := 0, t := 1 }),
        ((5, 9), .pdd (387000) { m := 1119, r := 2 / 5, t := 2 } 560 1 28 100),
        ((5, 10), .pdd (157000) { m := 1119, r := 0, t := 1 } 560 0 0 1),
        ((5, 11), .dmax { m := 1090, r := 0, t := 1 }),
        ((7, 7), .pdd (28500000) { m := 1119, r := 0, t := 1 } 560 1 2 10),
        ((7, 8), .pdd (6020000) { m := 1119, r := 0, t := 1 } 560 0 0 1),
        ((7, 9), .pdd (1880000) { m := 1119, r := 0, t := 1 } 560 0 0 1)
      ]
    },
    {
      lamPrev := 2840200000000000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 17 / 1000, 9 / 400, 9 / 400, 73 / 2000, 93 / 2000, 7 / 125, 59 / 1000, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1959 / 10000000, 139 / 312500, 5931 / 10000000, 1977 / 2500000, 3671 / 2000000, 12237 / 5000000, 32633 / 10000000, 43511 / 10000000, 959 / 156250, 16367 / 2000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 13948 / 25,
        cert := { m := 1115, r := 21 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1090, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1090, r := 0, t := 1 }),
        ((7, 7), .pdd (24000000) { m := 1117, r := 1 / 2, t := 2 } 559 1 24 100),
        ((7, 8), .pdd (5150000) { m := 1117, r := 0, t := 1 } 559 0 0 1),
        ((7, 9), .pdd (1630000) { m := 1117, r := 0, t := 1 } 559 0 0 1)
      ]
    },
    {
      lamPrev := 2558300000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 17 / 1000, 9 / 400, 23 / 1000, 73 / 2000, 93 / 2000, 57 / 1000, 59 / 1000, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [2249 / 10000000, 4599 / 10000000, 1533 / 2500000, 511 / 625000, 2277 / 1250000, 759 / 312500, 253 / 78125, 43179 / 10000000, 959 / 156250, 16367 / 2000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 27813 / 50,
        cert := { m := 1112, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1090, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1090, r := 0, t := 1 }),
        ((4, 10), .pdd (76800) { m := 1115, r := 4 / 5, t := 2 } 558 0 0 1),
        ((4, 11), .dmax { m := 1090, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1090, r := 0, t := 1 }),
        ((7, 7), .pdd (21000000) { m := 1115, r := 4 / 5, t := 2 } 558 0 0 1),
        ((7, 8), .pdd (4560000) { m := 1115, r := 0, t := 1 } 558 0 0 1),
        ((7, 9), .pdd (1460000) { m := 1115, r := 0, t := 1 } 558 0 0 1)
      ]
    },
    {
      lamPrev := 2078800000000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 17 / 1000, 9 / 400, 3 / 125, 73 / 2000, 93 / 2000, 59 / 1000, 59 / 1000, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [2889 / 10000000, 49 / 100000, 3267 / 5000000, 1089 / 1250000, 717 / 400000, 23901 / 10000000, 7967 / 2500000, 42491 / 10000000, 959 / 156250, 16367 / 2000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 2213 / 4,
        cert := { m := 1106, r := 1 / 2, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1090, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1090, r := 0, t := 1 }),
        ((4, 10), .pdd (64200) { m := 1112, r := 0, t := 1 } 557 1 7 10),
        ((4, 11), .dmax { m := 1090, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1090, r := 0, t := 1 }),
        ((7, 7), .pdd (16100000) { m := 1112, r := 0, t := 1 } 557 2 37 100),
        ((7, 8), .pdd (3590000) { m := 1112, r := 0, t := 1 } 557 0 0 1),
        ((7, 9), .pdd (1170000) { m := 1112, r := 0, t := 1 } 557 0 0 1)
      ]
    },
    {
      lamPrev := 1426600000000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 17 / 1000, 9 / 400, 53 / 2000, 73 / 2000, 93 / 2000, 59 / 1000, 1 / 16, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [2889 / 10000000, 6129 / 10000000, 2043 / 2500000, 681 / 625000, 4589 / 2500000, 979 / 400000, 16317 / 5000000, 5439 / 1250000, 1813 / 312500, 15471 / 2000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 27401 / 50,
        cert := { m := 1096, r := 1 / 25, t := 2 }
      },
      closures := [
        ((4, 10), .pdd (45000) { m := 1106, r := 1 / 2, t := 4 } 554 16 468 10000),
        ((4, 11), .dmax { m := 1090, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1090, r := 0, t := 1 }),
        ((8, 6), .pdd (242000000) { m := 1106, r := 1 / 2, t := 2 } 554 2 375 1000),
        ((8, 7), .pdd (31400000) { m := 1106, r := 0, t := 1 } 554 0 0 1),
        ((8, 8), .pdd (7330000) { m := 1106, r := 0, t := 1 } 554 0 0 1)
      ]
    },
    {
      lamPrev := 742050000000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 17 / 1000, 9 / 400, 29 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 143 / 2000, 19 / 250, 169 / 2000, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [2889 / 10000000, 7439 / 10000000, 9919 / 10000000, 3347 / 2500000, 9091 / 5000000, 24243 / 10000000, 1293 / 400000, 431 / 100000, 57467 / 10000000, 76623 / 10000000, 179577 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 54387 / 100,
        cert := { m := 1087, r := 37 / 50, t := 4 }
      },
      closures := [
        ((4, 10), .pdd (27200) { m := 1096, r := 0, t := 1 } 549 1 9 10),
        ((4, 11), .dmax { m := 1090, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1090, r := 0, t := 1 }),
        ((8, 6), .pdd (84000000) { m := 1096, r := 0, t := 1 } 549 8 1225 10000),
        ((8, 7), .pdd (12200000) { m := 1096, r := 0, t := 1 } 549 0 0 1),
        ((8, 8), .pdd (3100000) { m := 1096, r := 0, t := 1 } 549 0 0 1),
        ((10, 5), .pdd (7990000000) { m := 1096, r := 0, t := 1 } 549 16 61 1000),
        ((10, 6), .pdd (439000000) { m := 1096, r := 0, t := 1 } 549 0 0 1)
      ]
    }
  ]
}

theorem chain_16_G_m0_r0_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_mid0_sixteen_W_G none caps_16_w8_1 chain_16_G_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_sixteen_W_G_m0
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (_hgenum : GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16)
    (hprime_divs : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_sixteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 16 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_sixteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_sixteen_W_G primes_sixteen_W_G
    457 0 0 1 modulus_sixteen_W_G primes_sixteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_sixteen_W_G.toFinset, q) = NQ_sixteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_sixteen_W_G_eq.symm)
  have hdvd : 12252240 * NQ_sixteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_16_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 16) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_sixteen_W_G) (Q := primes_sixteen_W_G.toFinset) (facs := facsBase16)
    (tab := GcdShiftGen.dmaxTable 16) (Mn := StagedCells.sharpM_16)
    (B_mid := B_mid0_sixteen_W_G) (H0 := 1320) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_16_ok hdvd GcdShiftGen.checkDmaxTable_16_ok sharpM_16_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_16_w8_1 chain_16_G_m0_r0
    rfl (by norm_num [chain_16_G_m0_r0]) rfl (by norm_num [chain_16_G_m0_r0])
    (fun k₀ hmax => h0_shape_sixteen_1320 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_16_G_m0_r0, caps_16_w8_1] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w8_1_ok j hj1 hjle R hR0
        (by simpa [caps_16_w8_1] using hRle) (by simpa [caps_16_w8_1] using hcap_ne) s hs)
    chain_16_G_m0_r0_ok

def B_mid1_sixteen_W_G : ℚ := 544

def chain_16_G_m1_r0 : WIntervalChainRat := {
  r := 0,
  X := 128 / 165,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
    B' := 29293 / 50,
    cert := { m := 1171, r := 18 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 84082000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 17 / 1000, 9 / 400, 29 / 1000, 73 / 2000, 93 / 2000, 109 / 2000, 9 / 136, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [27 / 500000, 2361 / 5000000, 787 / 1250000, 8689 / 10000000, 3347 / 2500000, 307 / 156250, 28077 / 10000000, 9359 / 2500000, 56357 / 10000000, 53641 / 5000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 14293 / 25,
        cert := { m := 1143, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .dmax { m := 1088, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1088, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1088, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1088, r := 0, t := 1 }),
        ((4, 11), .dmax { m := 1088, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1088, r := 0, t := 1 }),
        ((5, 10), .pdd (19500) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((5, 11), .dmax { m := 1088, r := 0, t := 1 }),
        ((6, 9), .pdd (85000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((6, 10), .pdd (46200) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((7, 8), .pdd (379000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((7, 9), .pdd (172000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((8, 7), .pdd (2440000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((8, 8), .pdd (838000) { m := 1090, r := 0, t := 1 } 545 0 0 1)
      ]
    },
    {
      lamPrev := 14365000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 1 / 80, 19 / 1000, 9 / 400, 29 / 1000, 79 / 2000, 93 / 2000, 59 / 1000, 133 / 2000, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 463 / 1000000, 3087 / 5000000, 1029 / 1250000, 3347 / 2500000, 11049 / 5000000, 5893 / 2000000, 39287 / 10000000, 52383 / 10000000, 21113 / 2000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 28251 / 50,
        cert := { m := 1130, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 15), .dmax { m := 1088, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 1088, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1088, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1088, r := 0, t := 1 }),
        ((6, 8), .pdd (295000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((6, 9), .pdd (125000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((6, 10), .pdd (64200) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((8, 7), .pdd (3970000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((8, 8), .pdd (1250000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((9, 6), .pdd (45500000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((9, 7), .pdd (8820000) { m := 1090, r := 0, t := 1 } 545 0 0 1)
      ]
    },
    {
      lamPrev := 6216900000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 27 / 2000, 9 / 400, 9 / 400, 67 / 2000, 9 / 200, 103 / 2000, 59 / 1000, 3 / 40, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1209 / 10000000, 463 / 1000000, 3087 / 5000000, 1029 / 1250000, 3671 / 2000000, 12237 / 5000000, 32633 / 10000000, 43511 / 10000000, 959 / 156250, 16367 / 2000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 28041 / 50,
        cert := { m := 1121, r := 16 / 25, t := 4 }
      },
      closures := [
        ((2, 12), .dmax { m := 1088, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1088, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1088, r := 0, t := 1 }),
        ((3, 11), .dmax { m := 1088, r := 0, t := 1 }),
        ((3, 12), .dmax { m := 1088, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 1088, r := 0, t := 1 }),
        ((5, 9), .pdd (62500) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((5, 10), .pdd (31300) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((5, 11), .dmax { m := 1088, r := 0, t := 1 }),
        ((6, 8), .pdd (301000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((6, 9), .pdd (123000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((6, 10), .pdd (61700) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((7, 7), .pdd (2440000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((7, 8), .pdd (735000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((7, 9), .pdd (301000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((9, 6), .pdd (46000000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((9, 7), .pdd (8440000) { m := 1090, r := 0, t := 1 } 545 0 0 1)
      ]
    },
    {
      lamPrev := 3675000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 9 / 400, 9 / 400, 73 / 2000, 93 / 2000, 7 / 125, 59 / 1000, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1439 / 10000000, 2287 / 5000000, 6099 / 10000000, 8133 / 10000000, 3671 / 2000000, 12237 / 5000000, 32633 / 10000000, 43511 / 10000000, 959 / 156250, 16367 / 2000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 13993 / 25,
        cert := { m := 1119, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1088, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1088, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 1088, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1088, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1088, r := 0, t := 1 }),
        ((5, 9), .pdd (63300) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((5, 10), .pdd (31200) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((5, 11), .dmax { m := 1088, r := 0, t := 1 }),
        ((6, 8), .pdd (337000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((6, 9), .pdd (135000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((6, 10), .pdd (66800) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((7, 7), .pdd (2450000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((7, 8), .pdd (719000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((7, 9), .pdd (288000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((9, 6), .pdd (56400000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((9, 7), .pdd (9990000) { m := 1090, r := 0, t := 1 } 545 0 0 1)
      ]
    },
    {
      lamPrev := 3202400000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 33 / 2000, 9 / 400, 23 / 1000, 73 / 2000, 93 / 2000, 23 / 400, 59 / 1000, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1689 / 10000000, 2367 / 5000000, 6313 / 10000000, 4209 / 5000000, 2277 / 1250000, 759 / 312500, 253 / 78125, 43179 / 10000000, 959 / 156250, 16367 / 2000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 11157 / 20,
        cert := { m := 1115, r := 7 / 10, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1088, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1088, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 1088, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1088, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1088, r := 0, t := 1 }),
        ((4, 10), .pdd (18100) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((4, 11), .dmax { m := 1088, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1088, r := 0, t := 1 }),
        ((7, 7), .pdd (2430000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((7, 8), .pdd (707000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((7, 9), .pdd (282000) { m := 1090, r := 0, t := 1 } 545 0 0 1)
      ]
    },
    {
      lamPrev := 2536900000000000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 17 / 1000, 9 / 400, 3 / 125, 73 / 2000, 93 / 2000, 59 / 1000, 59 / 1000, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [1959 / 10000000, 2563 / 5000000, 1367 / 2000000, 4557 / 5000000, 717 / 400000, 23901 / 10000000, 7967 / 2500000, 42491 / 10000000, 959 / 156250, 16367 / 2000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 55527 / 100,
        cert := { m := 1110, r := 27 / 50, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1088, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1088, r := 0, t := 1 }),
        ((2, 12), .dmax { m := 1088, r := 0, t := 1 }),
        ((2, 13), .dmax { m := 1088, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 1088, r := 0, t := 1 }),
        ((4, 10), .pdd (18200) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((4, 11), .dmax { m := 1088, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1088, r := 0, t := 1 }),
        ((7, 7), .pdd (2500000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((7, 8), .pdd (721000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((7, 9), .pdd (285000) { m := 1090, r := 0, t := 1 } 545 0 0 1)
      ]
    },
    {
      lamPrev := 1837700000000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 17 / 1000, 9 / 400, 51 / 2000, 73 / 2000, 93 / 2000, 59 / 1000, 1 / 16, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [2889 / 10000000, 2811 / 5000000, 7497 / 10000000, 2499 / 2500000, 9253 / 5000000, 987 / 400000, 329 / 100000, 43867 / 10000000, 5849 / 1000000, 77987 / 10000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 5497 / 10,
        cert := { m := 1099, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 14), .dmax { m := 1088, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 1088, r := 0, t := 1 }),
        ((4, 10), .pdd (18300) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((4, 11), .dmax { m := 1088, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1088, r := 0, t := 1 }),
        ((8, 6), .pdd (45400000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((8, 7), .pdd (7690000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((8, 8), .pdd (2180000) { m := 1090, r := 0, t := 1 } 545 0 0 1)
      ]
    },
    {
      lamPrev := 915430000000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 17 / 1000, 9 / 400, 29 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 7 / 100, 19 / 250, 10 / 119, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [2889 / 10000000, 7439 / 10000000, 9919 / 10000000, 3347 / 2500000, 3591 / 2000000, 1197 / 500000, 31921 / 10000000, 21281 / 5000000, 227 / 40000, 75667 / 10000000, 182721 / 10000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 54433 / 100,
        cert := { m := 1088, r := 33 / 50, t := 4 }
      },
      closures := [
        ((4, 10), .pdd (18500) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((4, 11), .dmax { m := 1088, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 1088, r := 0, t := 1 }),
        ((8, 6), .pdd (45800000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((8, 7), .pdd (7390000) { m := 1090, r := 0, t := 1 } 545 0 0 1),
        ((8, 8), .pdd (2020000) { m := 1090, r := 0, t := 1 } 545 0 0 1)
      ]
    },
    {
      lamPrev := 468020000000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 17 / 1000, 9 / 400, 29 / 1000, 77 / 2000, 97 / 2000, 59 / 1000, 19 / 250, 19 / 250, 37 / 400, 11 / 102, 12 / 85, 13 / 68, 14 / 51, 15 / 34],
        ds := [2889 / 10000000, 7439 / 10000000, 9919 / 10000000, 3347 / 2500000, 2047 / 1000000, 13647 / 5000000, 4549 / 1250000, 48523 / 10000000, 32349 / 5000000, 50173 / 5000000, 26759 / 2000000, 41499 / 1250000, 664639 / 10000000, 388033 / 2500000, 1192691 / 2500000],
        B' := 13483 / 25,
        cert := { m := 1078, r := 16 / 25, t := 4 }
      },
      closures := [
        ((5, 8), .pdd (270000) { m := 1088, r := 3 / 5, t := 2 } 545 4 167 1000),
        ((5, 9), .pdd (101000) { m := 1088, r := 0, t := 1 } 545 0 0 1),
        ((5, 10), .pdd (47100) { m := 1088, r := 0, t := 1 } 545 0 0 1),
        ((5, 11), .dmax { m := 1088, r := 0, t := 1 }),
        ((6, 7), .pdd (2160000) { m := 1088, r := 3 / 5, t := 4 } 545 8 837 10000),
        ((6, 8), .pdd (579000) { m := 1088, r := 0, t := 1 } 545 0 0 1),
        ((6, 9), .pdd (217000) { m := 1088, r := 0, t := 1 } 545 0 0 1),
        ((6, 10), .pdd (101000) { m := 1088, r := 0, t := 1 } 545 0 0 1),
        ((8, 6), .pdd (43800000) { m := 1088, r := 0, t := 1 } 545 1 6 10),
        ((8, 7), .pdd (6900000) { m := 1088, r := 0, t := 1 } 545 0 0 1),
        ((8, 8), .pdd (1850000) { m := 1088, r := 0, t := 1 } 545 0 0 1),
        ((10, 5), .pdd (3200000000) { m := 1088, r := 3 / 5, t := 2 } 545 4 167 1000),
        ((10, 6), .pdd (198000000) { m := 1088, r := 0, t := 1 } 545 0 0 1)
      ]
    }
  ]
}

theorem chain_16_G_m1_r0_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_mid1_sixteen_W_G (some B_mid0_sixteen_W_G) caps_16_w8_1 chain_16_G_m1_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_sixteen_W_G_m1
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16)
    (hprime_divs : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_sixteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 16 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_sixteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_sixteen_W_G primes_sixteen_W_G
    457 0 0 1 modulus_sixteen_W_G primes_sixteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_sixteen_W_G.toFinset, q) = NQ_sixteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_sixteen_W_G_eq.symm)
  have hdvd : 12252240 * NQ_sixteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_16_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 16) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_sixteen_W_G) (Q := primes_sixteen_W_G.toFinset) (facs := facsBase16)
    (tab := GcdShiftGen.dmaxTable 16) (Mn := StagedCells.sharpM_16)
    (B_mid := B_mid1_sixteen_W_G) (H0 := 1320) (B_prior := (some B_mid0_sixteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_16_ok hdvd GcdShiftGen.checkDmaxTable_16_ok sharpM_16_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_sixteen_W_G_m0 hprev hgenum hprime_divs v hv hprim) (by norm_num)
    caps_16_w8_1 chain_16_G_m1_r0
    rfl (by norm_num [chain_16_G_m1_r0]) rfl (by norm_num [chain_16_G_m1_r0])
    (fun k₀ hmax => h0_shape_sixteen_1320 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_16_G_m1_r0, caps_16_w8_1] using rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w8_1_ok j hj1 hjle R hR0
        (by simpa [caps_16_w8_1] using hRle) (by simpa [caps_16_w8_1] using hcap_ne) s hs)
    chain_16_G_m1_r0_ok

def B_mid2_sixteen_W_G : ℚ := 459

def chain_16_G_m2_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 20469760 / 3127,
  Dcell := 1999,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
    B' := 55641 / 100,
    cert := { m := 1112, r := 41 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 501810000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 13 / 1000, 9 / 400, 17 / 500, 9 / 200, 103 / 2000, 59 / 1000, 3 / 40, 10 / 119],
        ds := [27 / 500000, 1919 / 10000000, 2149 / 5000000, 843 / 625000, 3671 / 2000000, 12237 / 5000000, 32633 / 10000000, 43511 / 10000000, 959 / 156250, 16367 / 2000000],
        B' := 54381 / 100,
        cert := { m := 1087, r := 31 / 50, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (2860) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((3, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 11), .pdd (9200) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((4, 12), .pdd (6240) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((5, 9), .pdd (54200) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((5, 10), .pdd (29400) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((5, 11), .pdd (18200) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((6, 8), .pdd (261000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((6, 9), .pdd (109000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((6, 10), .pdd (59400) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((7, 7), .pdd (2070000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((7, 8), .pdd (639000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((7, 9), .pdd (268000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((8, 7), .pdd (4710000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((8, 8), .pdd (1450000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((9, 6), .pdd (37900000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((9, 7), .pdd (7180000) { m := 1088, r := 0, t := 1 } 544 0 0 1)
      ]
    },
    {
      lamPrev := 103870000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 17 / 1000, 29 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 133 / 2000, 19 / 250, 10 / 119],
        ds := [27 / 500000, 1919 / 10000000, 4549 / 5000000, 3477 / 2500000, 1159 / 625000, 12363 / 5000000, 32969 / 10000000, 43959 / 10000000, 58613 / 10000000, 78151 / 10000000],
        B' := 53797 / 100,
        cert := { m := 1075, r := 47 / 50, t := 6 }
      },
      closures := [
        ((3, 12), .pdd (3060) { m := 1087, r := 0, t := 1 } 544 0 0 1),
        ((3, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 10), .pdd (15900) { m := 1087, r := 3 / 5, t := 2 } 544 1 1 10),
        ((4, 11), .pdd (9450) { m := 1087, r := 0, t := 1 } 544 0 0 1),
        ((4, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((5, 9), .pdd (76300) { m := 1087, r := 0, t := 1 } 544 0 0 1),
        ((5, 10), .pdd (39500) { m := 1087, r := 0, t := 1 } 544 0 0 1),
        ((5, 11), .pdd (23500) { m := 1087, r := 0, t := 1 } 544 0 0 1),
        ((6, 8), .pdd (412000) { m := 1087, r := 0, t := 1 } 544 0 0 1),
        ((6, 9), .pdd (163000) { m := 1087, r := 0, t := 1 } 544 0 0 1),
        ((6, 10), .pdd (84400) { m := 1087, r := 0, t := 1 } 544 0 0 1),
        ((7, 7), .pdd (2710000) { m := 1087, r := 0, t := 1 } 544 0 0 1),
        ((7, 8), .pdd (774000) { m := 1087, r := 0, t := 1 } 544 0 0 1),
        ((7, 9), .pdd (306000) { m := 1087, r := 0, t := 1 } 544 0 0 1),
        ((8, 6), .pdd (35900000) { m := 1087, r := 3 / 5, t := 4 } 544 1 19 100),
        ((8, 7), .pdd (6140000) { m := 1087, r := 0, t := 1 } 544 0 0 1),
        ((8, 8), .pdd (1760000) { m := 1087, r := 0, t := 1 } 544 0 0 1),
        ((9, 6), .pdd (73200000) { m := 1087, r := 0, t := 1 } 544 0 0 1),
        ((9, 7), .pdd (12500000) { m := 1087, r := 0, t := 1 } 544 0 0 1)
      ]
    },
    {
      lamPrev := 50084000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 17 / 1000, 29 / 1000, 37 / 1000, 47 / 1000, 59 / 1000, 19 / 250, 19 / 250, 183 / 2000],
        ds := [27 / 500000, 1919 / 10000000, 4549 / 5000000, 15837 / 10000000, 21117 / 10000000, 7039 / 2500000, 18771 / 5000000, 50057 / 10000000, 66743 / 10000000, 103839 / 10000000],
        B' := 26473 / 50,
        cert := { m := 1058, r := 23 / 25, t := 6 }
      },
      closures := [
        ((5, 8), .pdd (110000) { m := 1075, r := 9 / 10, t := 2 } 538 0 0 1),
        ((5, 9), .pdd (46300) { m := 1075, r := 0, t := 1 } 538 0 0 1),
        ((5, 10), .pdd (25300) { m := 1075, r := 0, t := 1 } 538 0 0 1),
        ((5, 11), .pdd (15700) { m := 1075, r := 0, t := 1 } 538 0 0 1),
        ((6, 7), .pdd (750000) { m := 1075, r := 9 / 10, t := 4 } 538 0 0 1),
        ((6, 8), .pdd (234000) { m := 1075, r := 0, t := 1 } 538 0 0 1),
        ((6, 9), .pdd (99200) { m := 1075, r := 0, t := 1 } 538 0 0 1),
        ((6, 10), .pdd (54100) { m := 1075, r := 0, t := 1 } 538 0 0 1),
        ((8, 6), .pdd (11500000) { m := 1075, r := 9 / 10, t := 2 } 538 0 0 1),
        ((8, 7), .pdd (2240000) { m := 1075, r := 0, t := 1 } 538 0 0 1),
        ((8, 8), .pdd (702000) { m := 1075, r := 0, t := 1 } 538 0 0 1),
        ((10, 5), .pdd (643000000) { m := 1075, r := 47 / 50, t := 6 } 538 1 3 100),
        ((10, 6), .pdd (54100000) { m := 1075, r := 0, t := 1 } 538 0 0 1)
      ]
    },
    {
      lamPrev := 17290000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 43 / 2000, 61 / 2000, 93 / 2000, 59 / 1000, 127 / 2000, 19 / 250, 83 / 1000, 199 / 2000],
        ds := [27 / 500000, 2349 / 10000000, 13999 / 10000000, 9333 / 5000000, 3111 / 1250000, 1037 / 312500, 22123 / 5000000, 11799 / 2000000, 3933 / 500000, 120437 / 10000000],
        B' := 51533 / 100,
        cert := { m := 1030, r := 33 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 11), .pdd (1430) { m := 1058, r := 9 / 10, t := 4 } 530 4 135 1000),
        ((3, 12), .pdd (1020) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((3, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 9), .pdd (8910) { m := 1058, r := 9 / 10, t := 2 } 530 1 5 10),
        ((4, 10), .pdd (5250) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((4, 11), .pdd (3460) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((4, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((5, 8), .pdd (33300) { m := 1058, r := 0, t := 1 } 530 1 5 10),
        ((5, 9), .pdd (15600) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((5, 10), .pdd (9170) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((5, 11), .pdd (6050) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((6, 7), .pdd (185000) { m := 1058, r := 9 / 10, t := 2 } 530 1 5 10),
        ((6, 8), .pdd (66000) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((6, 9), .pdd (30800) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((6, 10), .pdd (18200) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((7, 6), .pdd (2040000) { m := 1058, r := 9 / 10, t := 4 } 530 8 67 1000),
        ((7, 7), .pdd (478000) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((7, 8), .pdd (170000) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((7, 9), .pdd (79600) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((9, 5), .pdd (77300000) { m := 1058, r := 9 / 10, t := 4 } 530 4 135 1000),
        ((9, 6), .pdd (8590000) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((9, 7), .pdd (2010000) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((10, 5), .pdd (120000000) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((10, 6), .pdd (13400000) { m := 1058, r := 0, t := 1 } 530 0 0 1)
      ]
    },
    {
      lamPrev := 2953100000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 1 / 40, 73 / 2000, 51 / 1000, 3 / 50, 303 / 4000, 177 / 2000, 199 / 2000, 199 / 2000],
        ds := [27 / 500000, 1427 / 2500000, 14451 / 10000000, 19269 / 10000000, 6423 / 2500000, 2141 / 625000, 1827 / 400000, 609 / 100000, 81201 / 10000000, 108269 / 10000000],
        B' := 50729 / 100,
        cert := { m := 1014, r := 29 / 50, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (142) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((2, 14), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 10), .pdd (668) { m := 1030, r := 3 / 5, t := 2 } 516 4 167 1000),
        ((3, 11), .pdd (488) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((3, 12), .pdd (379) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((3, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 9), .pdd (2200) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((4, 10), .pdd (1470) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((4, 11), .pdd (1080) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((4, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((5, 7), .pdd (17200) { m := 1030, r := 3 / 5, t := 4 } 516 8 83 1000),
        ((5, 8), .pdd (7640) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((5, 9), .pdd (4200) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((5, 10), .pdd (2810) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((5, 11), .dmax { m := 918, r := 0, t := 1 }),
        ((6, 6), .pdd (122000) { m := 1030, r := 3 / 5, t := 2 } 516 4 167 1000),
        ((6, 7), .pdd (38700) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((6, 8), .pdd (17200) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((6, 9), .pdd (9440) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((6, 10), .pdd (6320) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((7, 6), .pdd (211000) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((7, 7), .pdd (67100) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((7, 8), .pdd (29800) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((7, 9), .pdd (16400) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((8, 5), .pdd (2260000) { m := 1030, r := 3 / 5, t := 2 } 516 8 83 1000),
        ((8, 6), .pdd (397000) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((8, 7), .pdd (126000) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((8, 8), .pdd (56000) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((9, 5), .pdd (4400000) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((9, 6), .pdd (773000) { m := 1030, r := 0, t := 1 } 516 0 0 1),
        ((9, 7), .pdd (245000) { m := 1030, r := 0, t := 1 } 516 0 0 1)
      ]
    },
    {
      lamPrev := 1082200000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 7 / 500, 29 / 1000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 199 / 2000, 121 / 1000],
        ds := [27 / 500000, 3649 / 5000000, 19929 / 10000000, 6643 / 2500000, 3543 / 1000000, 47241 / 10000000, 15747 / 2500000, 16797 / 2000000, 5599 / 500000, 189611 / 10000000],
        B' := 9657 / 20,
        cert := { m := 965, r := 7 / 10, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (100) { m := 1014, r := 0, t := 1 } 508 1 7 10),
        ((2, 13), .pdd (85) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((2, 14), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 10), .pdd (320) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((3, 11), .pdd (247) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((3, 12), .pdd (202) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((3, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 8), .pdd (1610) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((4, 9), .pdd (972) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((4, 10), .pdd (700) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((4, 11), .pdd (542) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((4, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((5, 7), .pdd (7070) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((5, 8), .pdd (3560) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((5, 9), .pdd (2150) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((5, 10), .pdd (1550) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((5, 11), .dmax { m := 918, r := 0, t := 1 }),
        ((6, 6), .pdd (38600) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((6, 7), .pdd (14600) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((6, 8), .pdd (7340) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((6, 9), .pdd (4430) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((6, 10), .pdd (3190) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((8, 5), .pdd (593000) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((8, 6), .pdd (135000) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((8, 7), .pdd (51200) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((8, 8), .pdd (25700) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((10, 4), .pdd (20130000) { m := 1014, r := 29 / 50, t := 4 } 508 64 11 1000),
        ((10, 5), .pdd (1650000) { m := 1014, r := 0, t := 1 } 508 0 0 1),
        ((10, 6), .pdd (377000) { m := 1014, r := 0, t := 1 } 508 0 0 1)
      ]
    },
    {
      lamPrev := 50951000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200, 491 / 4000],
        ds := [1439 / 10000000, 1921 / 1250000, 2101 / 1000000, 14501 / 5000000, 3867 / 1000000, 1289 / 250000, 68747 / 10000000, 91663 / 10000000, 61109 / 5000000, 81479 / 5000000],
        B' := 11641 / 25,
        cert := { m := 931, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (747 / 100) { m := 965, r := 7 / 10, t := 2 } 483 1 1 10),
        ((1, 15), .dmax { m := 918, r := 0, t := 1 }),
        ((2, 11), .pdd (96 / 5) { m := 965, r := 0, t := 1 } 483 0 0 1),
        ((2, 12), .pdd (181 / 10) { m := 965, r := 0, t := 1 } 483 0 0 1),
        ((2, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 9), .pdd (573 / 10) { m := 965, r := 0, t := 1 } 483 0 0 1),
        ((3, 10), .pdd (103 / 2) { m := 965, r := 0, t := 1 } 483 0 0 1),
        ((3, 11), .pdd (95 / 2) { m := 965, r := 0, t := 1 } 483 0 0 1),
        ((3, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((9, 4), .pdd (61300) { m := 965, r := 0, t := 1 } 483 0 0 1),
        ((9, 5), .pdd (18900) { m := 965, r := 0, t := 1 } 483 0 0 1),
        ((9, 6), .pdd (9570) { m := 965, r := 0, t := 1 } 483 0 0 1),
        ((9, 7), .pdd (6140) { m := 965, r := 0, t := 1 } 483 0 0 1),
        ((10, 4), .pdd (95900) { m := 965, r := 0, t := 1 } 483 0 0 1),
        ((10, 5), .pdd (29600) { m := 965, r := 0, t := 1 } 483 0 0 1),
        ((10, 6), .pdd (15000) { m := 965, r := 0, t := 1 } 483 0 0 1)
      ]
    },
    {
      lamPrev := 5928400000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200, 491 / 4000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14501 / 5000000, 3867 / 1000000, 1289 / 250000, 68747 / 10000000, 91663 / 10000000, 61109 / 5000000, 81479 / 5000000],
        B' := 9173 / 20,
        cert := { m := 917, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (63 / 25) { m := 931, r := 0, t := 1 } 466 0 0 1),
        ((1, 14), .dmax { m := 918, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 918, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_G_m2_i0_r5_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_mid2_sixteen_W_G (some B_mid1_sixteen_W_G) caps_16_w8_1 chain_16_G_m2_i0_r5 = true := by
  decide +kernel

def chain_16_G_m2_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 375956480 / 1211,
  Dcell := 73429,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000],
    B' := 551,
    cert := { m := 1102, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 197750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 2 / 125, 1 / 40, 73 / 2000, 93 / 2000, 7 / 125, 59 / 1000, 19 / 250],
        ds := [27 / 500000, 1919 / 10000000, 3889 / 5000000, 13377 / 10000000, 4459 / 2500000, 11891 / 5000000, 3171 / 1000000, 1057 / 250000, 9179 / 1000000],
        B' := 26463 / 50,
        cert := { m := 1058, r := 13 / 25, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (2830) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((3, 13), .pdd (2030) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((4, 10), .pdd (16500) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((4, 11), .pdd (9950) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((4, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((5, 9), .pdd (63000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((5, 10), .pdd (33300) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((5, 11), .pdd (20100) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((6, 8), .pdd (310000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((6, 9), .pdd (135000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((6, 10), .pdd (71100) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((7, 7), .pdd (2040000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((7, 8), .pdd (660000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((7, 9), .pdd (287000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((8, 7), .pdd (5700000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((8, 8), .pdd (1840000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((9, 6), .pdd (45400000) { m := 1088, r := 0, t := 1 } 544 0 0 1),
        ((9, 7), .pdd (8320000) { m := 1088, r := 0, t := 1 } 544 0 0 1)
      ]
    },
    {
      lamPrev := 13047000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 9 / 400, 13 / 400, 93 / 2000, 23 / 400, 123 / 2000, 19 / 250, 161 / 2000],
        ds := [27 / 500000, 2349 / 10000000, 13159 / 10000000, 8773 / 5000000, 4679 / 2000000, 15597 / 5000000, 5199 / 1250000, 55457 / 10000000, 73943 / 10000000],
        B' := 51431 / 100,
        cert := { m := 1028, r := 31 / 50, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 11), .pdd (1420) { m := 1058, r := 0, t := 1 } 530 2 37 100),
        ((3, 12), .pdd (1010) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((3, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 9), .pdd (8570) { m := 1058, r := 1 / 2, t := 2 } 530 8 925 10000),
        ((4, 10), .pdd (5030) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((4, 11), .pdd (3300) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((4, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((5, 8), .pdd (32800) { m := 1058, r := 0, t := 1 } 530 1 7 10),
        ((5, 9), .pdd (16400) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((5, 10), .pdd (9600) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((5, 11), .pdd (6300) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((6, 7), .pdd (176000) { m := 1058, r := 1 / 2, t := 2 } 530 8 9 100),
        ((6, 8), .pdd (68500) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((6, 9), .pdd (34200) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((6, 10), .pdd (20100) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((7, 6), .pdd (1960000) { m := 1058, r := 1 / 2, t := 2 } 530 16 46 1000),
        ((7, 7), .pdd (466000) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((7, 8), .pdd (181000) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((7, 9), .pdd (90500) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((8, 6), .pdd (3390000) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((8, 7), .pdd (806000) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((8, 8), .pdd (313000) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((9, 5), .pdd (73600000) { m := 1058, r := 1 / 2, t := 2 } 530 8 92 1000),
        ((9, 6), .pdd (8380000) { m := 1058, r := 0, t := 1 } 530 0 0 1),
        ((9, 7), .pdd (1990000) { m := 1058, r := 0, t := 1 } 530 0 0 1)
      ]
    },
    {
      lamPrev := 2014400000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 11 / 400, 73 / 2000, 101 / 2000, 119 / 2000, 303 / 4000, 11 / 125, 199 / 2000],
        ds := [27 / 500000, 1427 / 2500000, 2001 / 1000000, 26681 / 10000000, 1423 / 400000, 23717 / 5000000, 31623 / 5000000, 84329 / 10000000, 112439 / 10000000],
        B' := 24187 / 50,
        cert := { m := 967, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (141) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((2, 14), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 10), .pdd (595) { m := 1028, r := 3 / 5, t := 2 } 515 8 86 1000),
        ((3, 11), .pdd (436) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((3, 12), .pdd (339) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((3, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 9), .pdd (2160) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((4, 10), .pdd (1450) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((4, 11), .pdd (1060) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((4, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((5, 7), .pdd (14453) { m := 1028, r := 31 / 50, t := 4 } 515 64 107 10000),
        ((5, 8), .pdd (7080) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((5, 9), .pdd (4200) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((5, 10), .pdd (2820) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((5, 11), .dmax { m := 918, r := 0, t := 1 }),
        ((6, 6), .pdd (98700) { m := 1028, r := 3 / 5, t := 2 } 515 8 86 1000),
        ((6, 7), .pdd (32500) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((6, 8), .pdd (15900) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((6, 9), .pdd (9440) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((6, 10), .pdd (6340) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((7, 6), .pdd (168000) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((7, 7), .pdd (55400) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((7, 8), .pdd (27200) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((7, 9), .pdd (16100) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((8, 5), .pdd (1740000) { m := 1028, r := 31 / 50, t := 4 } 515 32 215 10000),
        ((8, 6), .pdd (322000) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((8, 7), .pdd (106000) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((8, 8), .pdd (51900) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((9, 5), .pdd (3330000) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((9, 6), .pdd (616000) { m := 1028, r := 0, t := 1 } 515 0 0 1),
        ((9, 7), .pdd (203000) { m := 1028, r := 0, t := 1 } 515 0 0 1)
      ]
    },
    {
      lamPrev := 44094000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200],
        ds := [1689 / 10000000, 7559 / 5000000, 2101 / 1000000, 14547 / 5000000, 4849 / 1250000, 51723 / 10000000, 17241 / 2500000, 91953 / 10000000, 24521 / 2000000],
        B' := 11557 / 25,
        cert := { m := 924, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (198 / 25) { m := 967, r := 12 / 25, t := 4 } 484 4 65 1000),
        ((1, 15), .dmax { m := 918, r := 0, t := 1 }),
        ((2, 11), .pdd (43 / 2) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((2, 12), .pdd (20) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((2, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 9), .pdd (329 / 5) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((3, 10), .pdd (291 / 5) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((3, 11), .pdd (531 / 10) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((3, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 8), .pdd (181) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((4, 9), .pdd (153) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((4, 10), .pdd (136) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((4, 11), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((5, 7), .pdd (509) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((5, 8), .pdd (400) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((5, 9), .pdd (339) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((5, 10), .pdd (300) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((5, 11), .dmax { m := 918, r := 0, t := 1 }),
        ((6, 6), .pdd (1650) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((6, 7), .pdd (1050) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((6, 8), .pdd (826) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((6, 9), .pdd (699) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((6, 10), .pdd (618) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((8, 5), .pdd (11500) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((8, 6), .pdd (5770) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((8, 7), .pdd (3680) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((8, 8), .pdd (2900) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((9, 4), .pdd (64500) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((9, 5), .pdd (19500) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((9, 6), .pdd (9770) { m := 967, r := 0, t := 1 } 484 0 0 1),
        ((9, 7), .pdd (6230) { m := 967, r := 0, t := 1 } 484 0 0 1)
      ]
    },
    {
      lamPrev := 3015800000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14547 / 5000000, 4849 / 1250000, 51723 / 10000000, 17241 / 2500000, 91953 / 10000000, 24521 / 2000000],
        B' := 11411 / 25,
        cert := { m := 912, r := 22 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (219 / 100) { m := 924, r := 0, t := 1 } 463 0 0 1),
        ((1, 14), .dmax { m := 918, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 918, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_G_m2_i0_r6_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_mid2_sixteen_W_G (some B_mid1_sixteen_W_G) caps_16_w8_1 chain_16_G_m2_i0_r6 = true := by
  decide +kernel

def chain_16_G_m2_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 2255738880 / 373,
  Dcell := 1101435,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000],
    B' := 53457 / 100,
    cert := { m := 1069, r := 7 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 19520000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 2000, 1 / 50, 29 / 1000, 43 / 1000, 103 / 2000, 59 / 1000, 19 / 250],
        ds := [27 / 500000, 2349 / 10000000, 3277 / 2500000, 8819 / 5000000, 25683 / 10000000, 6849 / 2000000, 2283 / 500000, 9179 / 1000000],
        B' := 49253 / 100,
        cert := { m := 985, r := 3 / 50, t := 2 }
      },
      closures := [
        ((2, 14), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 11), .pdd (2400) { m := 1069, r := 0, t := 1 } 535 1 4 10),
        ((3, 12), .pdd (1650) { m := 1069, r := 0, t := 1 } 535 0 0 1),
        ((3, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 10), .pdd (9200) { m := 1069, r := 0, t := 1 } 535 0 0 1),
        ((4, 11), .pdd (5780) { m := 1069, r := 0, t := 1 } 535 0 0 1),
        ((4, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((5, 8), .pdd (66440) { m := 1069, r := 7 / 50, t := 2 } 535 32 134 10000),
        ((5, 9), .pdd (30900) { m := 1069, r := 0, t := 1 } 535 0 0 1),
        ((5, 10), .pdd (17200) { m := 1069, r := 0, t := 1 } 535 0 0 1),
        ((5, 11), .pdd (10800) { m := 1069, r := 0, t := 1 } 535 0 0 1),
        ((6, 7), .pdd (429000) { m := 1069, r := 0, t := 1 } 535 1 43 100),
        ((6, 8), .pdd (153000) { m := 1069, r := 0, t := 1 } 535 0 0 1),
        ((6, 9), .pdd (71000) { m := 1069, r := 0, t := 1 } 535 0 0 1),
        ((6, 10), .pdd (39400) { m := 1069, r := 0, t := 1 } 535 0 0 1),
        ((7, 7), .pdd (997000) { m := 1069, r := 0, t := 1 } 535 0 0 1),
        ((7, 8), .pdd (355000) { m := 1069, r := 0, t := 1 } 535 0 0 1),
        ((7, 9), .pdd (165000) { m := 1069, r := 0, t := 1 } 535 0 0 1),
        ((8, 6), .pdd (6740000) { m := 1069, r := 0, t := 1 } 535 0 0 1),
        ((8, 7), .pdd (1560000) { m := 1069, r := 0, t := 1 } 535 0 0 1),
        ((8, 8), .pdd (554000) { m := 1069, r := 0, t := 1 } 535 0 0 1)
      ]
    },
    {
      lamPrev := 101890000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000],
        ds := [1209 / 10000000, 7799 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 417 / 80000, 69501 / 10000000, 92669 / 10000000],
        B' := 45297 / 100,
        cert := { m := 905, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 15), .dmax { m := 918, r := 0, t := 1 }),
        ((2, 11), .pdd (201 / 5) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((2, 12), .pdd (177 / 5) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((2, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 9), .pdd (144) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((3, 10), .pdd (117) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((3, 11), .pdd (497 / 5) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((3, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 8), .pdd (442) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((4, 9), .pdd (335) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((4, 10), .pdd (272) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((4, 11), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((5, 7), .pdd (1430) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((5, 8), .pdd (977) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((5, 9), .pdd (740) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((5, 10), .pdd (601) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((5, 11), .dmax { m := 918, r := 0, t := 1 }),
        ((6, 6), .pdd (5150) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((6, 7), .pdd (2960) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((6, 8), .pdd (2020) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((6, 9), .pdd (1530) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((6, 10), .pdd (1240) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((7, 6), .pdd (9910) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((7, 7), .pdd (5690) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((7, 8), .pdd (3880) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((7, 9), .pdd (2940) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((8, 5), .pdd (43100) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((8, 6), .pdd (18000) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((8, 7), .pdd (10400) { m := 985, r := 0, t := 1 } 493 0 0 1),
        ((8, 8), .pdd (7070) { m := 985, r := 0, t := 1 } 493 0 0 1)
      ]
    }
  ]
}

theorem chain_16_G_m2_i0_r7_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_mid2_sixteen_W_G (some B_mid1_sixteen_W_G) caps_16_w8_1 chain_16_G_m2_i0_r7 = true := by
  decide +kernel

def chain_16_G_m2_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 278151833600 / 1427,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000],
    B' := 12962 / 25,
    cert := { m := 1036, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1999500000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 53 / 2000, 73 / 2000, 97 / 2000, 59 / 1000, 303 / 4000],
        ds := [27 / 500000, 1427 / 2500000, 20157 / 10000000, 26877 / 10000000, 36831 / 10000000, 49109 / 10000000, 90273 / 10000000],
        B' := 9153 / 20,
        cert := { m := 915, r := 3 / 10, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (194) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((2, 14), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 10), .pdd (946) { m := 1036, r := 9 / 10, t := 4 } 519 4 13 100),
        ((3, 11), .pdd (664) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((3, 12), .pdd (500) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((3, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 9), .pdd (3480) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((4, 10), .pdd (2220) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((4, 11), .pdd (1560) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((4, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((5, 7), .pdd (29000) { m := 1036, r := 24 / 25, t := 6 } 519 8 65 1000),
        ((5, 8), .pdd (13100) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((5, 9), .pdd (7260) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((5, 10), .pdd (4630) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((5, 11), .dmax { m := 918, r := 0, t := 1 }),
        ((6, 7), .pdd (61700) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((6, 8), .pdd (27800) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((6, 9), .pdd (15500) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((6, 10), .pdd (9860) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((7, 6), .pdd (321000) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((7, 7), .pdd (103000) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((7, 8), .pdd (46700) { m := 1036, r := 0, t := 1 } 519 0 0 1),
        ((7, 9), .pdd (25900) { m := 1036, r := 0, t := 1 } 519 0 0 1)
      ]
    }
  ]
}

theorem chain_16_G_m2_i0_r8_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_mid2_sixteen_W_G (some B_mid1_sixteen_W_G) caps_16_w8_1 chain_16_G_m2_i0_r8 = true := by
  decide +kernel

def chain_16_G_m2_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 787320000000000 / 2171,
  Dcell := 38443359375,
  W_lo := 1 / 2,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000],
    B' := 53129 / 100,
    cert := { m := 1062, r := 29 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 7538000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 9 / 1000, 9 / 400, 71 / 2000, 93 / 2000, 59 / 1000],
        ds := [27 / 500000, 2699 / 10000000, 1063 / 625000, 5677 / 2000000, 37847 / 10000000, 6593 / 1250000],
        B' := 24317 / 50,
        cert := { m := 972, r := 17 / 25, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (512) { m := 1062, r := 0, t := 1 } 532 1 7 10),
        ((2, 14), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 11), .pdd (1920) { m := 1062, r := 0, t := 1 } 532 0 0 1),
        ((3, 12), .pdd (1330) { m := 1062, r := 0, t := 1 } 532 0 0 1),
        ((3, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 9), .pdd (11012) { m := 1062, r := 29 / 50, t := 4 } 532 32 221 10000),
        ((4, 10), .pdd (6200) { m := 1062, r := 0, t := 1 } 532 0 0 1),
        ((4, 11), .pdd (3940) { m := 1062, r := 0, t := 1 } 532 0 0 1),
        ((4, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((5, 8), .pdd (50100) { m := 1062, r := 0, t := 1 } 532 0 0 1),
        ((5, 9), .pdd (23800) { m := 1062, r := 0, t := 1 } 532 0 0 1),
        ((5, 10), .pdd (13400) { m := 1062, r := 0, t := 1 } 532 0 0 1),
        ((5, 11), .pdd (8520) { m := 1062, r := 0, t := 1 } 532 0 0 1),
        ((6, 7), .pdd (271000) { m := 1062, r := 0, t := 1 } 532 1 7 10),
        ((6, 8), .pdd (99200) { m := 1062, r := 0, t := 1 } 532 0 0 1),
        ((6, 9), .pdd (47100) { m := 1062, r := 0, t := 1 } 532 0 0 1),
        ((6, 10), .pdd (26500) { m := 1062, r := 0, t := 1 } 532 0 0 1)
      ]
    },
    {
      lamPrev := 27371000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000],
        ds := [2249 / 10000000, 7279 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6583 / 1250000],
        B' := 11482 / 25,
        cert := { m := 918, r := 14 / 25, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (977 / 100) { m := 972, r := 3 / 5, t := 2 } 487 2 3 10),
        ((1, 15), .dmax { m := 918, r := 0, t := 1 }),
        ((2, 11), .pdd (301 / 10) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((2, 12), .pdd (273 / 10) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((2, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 9), .pdd (100) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((3, 10), .pdd (847 / 10) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((3, 11), .pdd (149 / 2) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((3, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 8), .pdd (292) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((4, 9), .pdd (233) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((4, 10), .pdd (197) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((4, 11), .dmax { m := 918, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 918, r := 0, t := 1 }),
        ((5, 7), .pdd (879) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((5, 8), .pdd (645) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((5, 9), .pdd (515) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((5, 10), .pdd (436) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((5, 11), .dmax { m := 918, r := 0, t := 1 }),
        ((6, 6), .pdd (2850) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((6, 7), .pdd (1810) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((6, 8), .pdd (1330) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((6, 9), .pdd (1060) { m := 972, r := 0, t := 1 } 487 0 0 1),
        ((6, 10), .pdd (899) { m := 972, r := 0, t := 1 } 487 0 0 1)
      ]
    },
    {
      lamPrev := 929980000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6583 / 1250000],
        B' := 11386 / 25,
        cert := { m := 910, r := 22 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (43 / 20) { m := 918, r := 0, t := 1 } 460 0 0 1),
        ((1, 14), .dmax { m := 918, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 918, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_G_m2_i0_r9_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_mid2_sixteen_W_G (some B_mid1_sixteen_W_G) caps_16_w8_1 chain_16_G_m2_i0_r9 = true := by
  decide +kernel

private def Wlo_16_G_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_16_G_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 8

private def capsOf_16_G_m2 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_16_w8_1

private def chainOf_16_G_m2 (iv : Fin 1) (c : Fin 5) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_16_G_m2_i0_r5
  | _, 1 => chain_16_G_m2_i0_r6
  | _, 2 => chain_16_G_m2_i0_r7
  | _, 3 => chain_16_G_m2_i0_r8
  | _, _ => chain_16_G_m2_i0_r9

private def ivList_16_G_m2 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_sixteen_W_G_m2
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16)
    (hprime_divs : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_sixteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 16 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_sixteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_sixteen_W_G primes_sixteen_W_G
    457 0 0 1 modulus_sixteen_W_G primes_sixteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_sixteen_W_G.toFinset, q) = NQ_sixteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_sixteen_W_G_eq.symm)
  have hdvd : 12252240 * NQ_sixteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_16_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 16) (M := 2048)
    (by omega) hprev v hv hprim
    (D := 12252240) (N_Q := NQ_sixteen_W_G) (Q := primes_sixteen_W_G.toFinset) (facs := facsBase16)
    (tab := GcdShiftGen.dmaxTable 16) (Mn := StagedCells.sharpM_16)
    (B_mid := B_mid2_sixteen_W_G) (B_prior := (some B_mid1_sixteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_16_ok hdvd GcdShiftGen.checkDmaxTable_16_ok sharpM_16_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_sixteen_W_G_m1 hprev hgenum hprime_divs v hv hprim)
    ivList_16_G_m2 Wlo_16_G_m2 Whi_16_G_m2 capsOf_16_G_m2 (fun _ => Fin 5) chainOf_16_G_m2
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_16_G_m2], by norm_num [Wlo_16_G_m2]; linarith, by norm_num [Whi_16_G_m2]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_16 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_16_zero_4 a hra ha_le; omega
      · have hrow : effCapG_16 5 a ≤ 1999 := effCapG_16_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_16_G_m2 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_16_G_m2 iv ⟨0, by omega⟩).Dcell = 1999 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 16) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_16 6 a ≤ 73429 := effCapG_16_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_16_G_m2 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_16_G_m2 iv ⟨1, by omega⟩).Dcell = 73429 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 16) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_16 7 a ≤ 1101435 := effCapG_16_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_16_G_m2 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_16_G_m2 iv ⟨2, by omega⟩).Dcell = 1101435 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 16) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_16 8 a ≤ 27163265 := effCapG_16_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_16_G_m2 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_16_G_m2 iv ⟨3, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 16) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_16 9 a ≤ 38443359375 := effCapG_16_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_16_G_m2 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_16_G_m2 iv ⟨4, by omega⟩).Dcell = 38443359375 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_16_G_m2 iv ⟨4, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_16_G_m2 iv ⟨4, by omega⟩).Dcell = 38443359375 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_16_G_m2 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_16_G_m2_i0_r5 from rfl]; dsimp only [chain_16_G_m2_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (3127 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_G_m2 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_16_G_m2_i0_r6 from rfl]; dsimp only [chain_16_G_m2_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1211 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_G_m2 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_16_G_m2_i0_r7 from rfl]; dsimp only [chain_16_G_m2_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (373 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_G_m2 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_16_G_m2_i0_r8 from rfl]; dsimp only [chain_16_G_m2_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (1427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_G_m2 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_16_G_m2_i0_r9 from rfl]; dsimp only [chain_16_G_m2_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (2171 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w8_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_16_G_m2, caps_16_w8_1] using hRle) (by simpa [capsOf_16_G_m2, caps_16_w8_1] using hcap_ne) s hs
      simpa [Whi_16_G_m2] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_16_G_m2_i0_r5_ok
      · exact chain_16_G_m2_i0_r6_ok
      · exact chain_16_G_m2_i0_r7_ok
      · exact chain_16_G_m2_i0_r8_ok
      · exact chain_16_G_m2_i0_r9_ok

def chain_16_G_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 20469760 / 3127,
  Dcell := 1999,
  W_lo := 1 / 2,
  W_hi := 17 / 4,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
    B' := 111281 / 200,
    cert := { m := 1112, r := 81 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 501810000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 33 / 2000, 27 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 29 / 400, 19 / 250, 187 / 2000],
        ds := [27 / 500000, 1919 / 10000000, 2107 / 2500000, 3177 / 2000000, 21181 / 10000000, 14121 / 5000000, 37657 / 10000000, 5021 / 1000000, 66947 / 10000000, 59319 / 5000000],
        B' := 26443 / 50,
        cert := { m := 1057, r := 18 / 25, t := 6 }
      },
      closures := [
        ((3, 12), .pdd (123 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .pdd (33 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (1271 / 1000) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (19 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .pdd (267 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (44 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (143 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .pdd (107 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (221 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (15 / 4) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (611 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 7), .pdd (53 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 8), .pdd (83 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 9), .pdd (176 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 6), .pdd (39 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 7), .pdd (189 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 8), .pdd (369 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 6), .pdd (203 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 7), .pdd (246 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 5), .pdd (87 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 6), .pdd (119 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 16040000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 100, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 19 / 250, 9 / 100, 199 / 2000, 211 / 2000],
        ds := [27 / 500000, 1729 / 5000000, 2031 / 1250000, 10909 / 5000000, 29091 / 10000000, 9697 / 2500000, 25859 / 5000000, 34479 / 5000000, 11493 / 1250000, 122593 / 10000000],
        B' := 100681 / 200,
        cert := { m := 1006, r := 81 / 100, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (6 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 14), .pdd (147 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (38 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .pdd (99 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 9), .pdd (3 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (109 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (299 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 8), .pdd (113 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (84 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (491 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .pdd (168 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (68 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (447 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (133 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (971 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 6), .pdd (47 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 7), .pdd (453 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 8), .pdd (186 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 9), .pdd (111 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 5), .pdd (43 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 6), .pdd (17 / 4) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 7), .pdd (819 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 8), .pdd (27 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 5), .pdd (7 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 6), .pdd (867 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 7), .pdd (167 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 4), .pdd (41 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 5), .pdd (157 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 6), .pdd (97 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 665750000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 1000, 123 / 4000, 41 / 1000, 103 / 2000, 253 / 4000, 19 / 250, 363 / 4000, 43 / 400, 101 / 800],
        ds := [27 / 500000, 5509 / 5000000, 569 / 250000, 30347 / 10000000, 40463 / 10000000, 53951 / 10000000, 14387 / 2000000, 24593 / 2500000, 66023 / 5000000, 88031 / 5000000],
        B' := 94449 / 200,
        cert := { m := 944, r := 49 / 100, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (69 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 13), .pdd (41 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 14), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 9), .pdd (147 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 10), .pdd (97 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (123 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .pdd (3) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 8), .pdd (13 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 9), .pdd (171 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (453 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (143 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 7), .pdd (411 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (23 / 4) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (189 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((6, 6), .pdd (539 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (42 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (59 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (31 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (41 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 5), .pdd (249 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 6), .pdd (183 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 7), .pdd (143 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 8), .pdd (40) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 4), .pdd (333 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 5), .pdd (163 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 6), .pdd (30) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 7), .pdd (467 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 4), .pdd (51 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 5), .pdd (249 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 6), .pdd (229 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 13545000000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 253 / 4000, 19 / 250, 363 / 4000, 43 / 400, 101 / 800],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6693 / 1250000, 2231 / 312500, 24593 / 2500000, 66023 / 5000000, 88031 / 5000000],
        B' := 91221 / 200,
        cert := { m := 912, r := 21 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (123 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((1, 14), .pdd (27 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((1, 15), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 11), .pdd (67 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 12), .pdd (301 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 913, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_G_i0_r5_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_tgt_sixteen_W_G (some B_mid2_sixteen_W_G) caps_16_w17_4 chain_16_G_i0_r5 = true := by
  decide +kernel

def chain_16_G_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 375956480 / 1211,
  Dcell := 73429,
  W_lo := 1 / 2,
  W_hi := 17 / 4,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000],
    B' := 551,
    cert := { m := 1102, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 197750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 17 / 1000, 29 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 19 / 250, 19 / 250],
        ds := [27 / 500000, 1919 / 10000000, 4549 / 5000000, 15837 / 10000000, 21117 / 10000000, 7039 / 2500000, 18771 / 5000000, 50057 / 10000000, 66743 / 10000000],
        B' := 104759 / 200,
        cert := { m := 1047, r := 59 / 100, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (73 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .pdd (193 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (147 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (54 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .pdd (297 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (58 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (183 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .pdd (134 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (281 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (99 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (783 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 7), .pdd (257 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 8), .pdd (263 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 9), .pdd (232 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 6), .pdd (171 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 7), .pdd (401 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 8), .pdd (411 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 6), .pdd (253 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 7), .pdd (119 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 6594700000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 49 / 2000, 73 / 2000, 1 / 20, 31 / 500, 19 / 250, 363 / 4000, 199 / 2000],
        ds := [27 / 500000, 1427 / 2500000, 8879 / 5000000, 6711 / 2500000, 35793 / 10000000, 11931 / 2500000, 3977 / 625000, 84843 / 10000000, 28281 / 2500000],
        B' := 96879 / 200,
        cert := { m := 968, r := 79 / 100, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (123 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 14), .pdd (149 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 10), .pdd (32 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (43 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .pdd (221 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 9), .pdd (97 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (277 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (371 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 7), .pdd (36 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (249 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (77 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (137 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .pdd (367 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 6), .pdd (39 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (291 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (126 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (779 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (111 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 6), .pdd (287 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 7), .pdd (269 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 8), .pdd (931 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 9), .pdd (72 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 5), .pdd (213 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 6), .pdd (127 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 7), .pdd (19 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 8), .pdd (82 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 5), .pdd (89 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 6), .pdd (53 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 7), .pdd (99 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 47904000000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 253 / 4000, 19 / 250, 363 / 4000, 43 / 400],
        ds := [1959 / 10000000, 116 / 78125, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6693 / 1250000, 2231 / 312500, 24593 / 2500000, 66407 / 5000000],
        B' := 45941 / 100,
        cert := { m := 918, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 14), .pdd (119 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((1, 15), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 11), .pdd (48 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 12), .pdd (111 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 9), .pdd (82 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 10), .pdd (401 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (237 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 8), .pdd (6) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 9), .pdd (153 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (467 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 7), .pdd (49 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (66 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (169 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (103 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((6, 6), .pdd (149 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (271 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (173 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (211 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 4), .pdd (61 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 5), .pdd (55) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 6), .pdd (827 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 7), .pdd (111) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 2108400000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 253 / 4000, 19 / 250, 363 / 4000, 43 / 400],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6693 / 1250000, 2231 / 312500, 24593 / 2500000, 66407 / 5000000],
        B' := 90923 / 200,
        cert := { m := 909, r := 23 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (91 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((1, 14), .dmax { m := 913, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 913, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_G_i0_r6_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_tgt_sixteen_W_G (some B_mid2_sixteen_W_G) caps_16_w17_4 chain_16_G_i0_r6 = true := by
  decide +kernel

def chain_16_G_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 2255738880 / 373,
  Dcell := 1101435,
  W_lo := 1 / 2,
  W_hi := 17 / 4,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000],
    B' := 106913 / 200,
    cert := { m := 1069, r := 13 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 19520000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 9 / 1000, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 151 / 2000, 19 / 250],
        ds := [27 / 500000, 2699 / 10000000, 16437 / 10000000, 21917 / 10000000, 29223 / 10000000, 7793 / 2000000, 25977 / 5000000, 69273 / 10000000],
        B' := 24351 / 50,
        cert := { m := 974, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 13), .pdd (61 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 14), .pdd (3 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (141 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .pdd (37 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 9), .pdd (137 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (101 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (279 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .pdd (183 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (19 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (307 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (453 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .pdd (313 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (41 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (377 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (609 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (897 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 6), .pdd (39 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 7), .pdd (347 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 8), .pdd (637 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 9), .pdd (103 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 6), .pdd (111 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 7), .pdd (99 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 8), .pdd (91 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 51189000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 253 / 4000, 19 / 250, 363 / 4000],
        ds := [1689 / 10000000, 7559 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6693 / 1250000, 2231 / 312500, 24593 / 2500000],
        B' := 89927 / 200,
        cert := { m := 899, r := 27 / 100, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (6 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((1, 15), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 11), .pdd (187 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 12), .pdd (54 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 9), .pdd (317 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 10), .pdd (389 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (461 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 8), .pdd (577 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 9), .pdd (739 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (453 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 7), .pdd (467 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (127 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (163 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((6, 6), .pdd (127 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (191 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (261 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (167 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (41) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 6), .pdd (49 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 7), .pdd (184 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 8), .pdd (251 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 9), .pdd (643 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 5), .pdd (251 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 6), .pdd (433 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 7), .pdd (65) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 8), .pdd (887 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    }
  ]
}

theorem chain_16_G_i0_r7_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_tgt_sixteen_W_G (some B_mid2_sixteen_W_G) caps_16_w17_4 chain_16_G_i0_r7 = true := by
  decide +kernel

def chain_16_G_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 278151833600 / 1427,
  Dcell := 27163265,
  W_lo := 1 / 2,
  W_hi := 17 / 4,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000],
    B' := 12962 / 25,
    cert := { m := 1036, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1999500000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 27 / 2000, 29 / 1000, 41 / 1000, 103 / 2000, 253 / 4000, 19 / 250],
        ds := [27 / 500000, 1687 / 2500000, 11601 / 5000000, 30937 / 10000000, 33 / 8000, 11 / 2000, 36667 / 5000000],
        B' := 90781 / 200,
        cert := { m := 907, r := 81 / 100, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (61 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 13), .pdd (37 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 14), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 10), .pdd (73 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (191 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .pdd (239 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 8), .pdd (79 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 9), .pdd (233 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (321 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (209 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 7), .pdd (53 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (87 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (103 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (709 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((6, 6), .pdd (113 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (433 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (178 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (21 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (29 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 6), .pdd (217 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 7), .pdd (417 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 8), .pdd (137 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 9), .pdd (203 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    }
  ]
}

theorem chain_16_G_i0_r8_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_tgt_sixteen_W_G (some B_mid2_sixteen_W_G) caps_16_w17_4 chain_16_G_i0_r8 = true := by
  decide +kernel

def chain_16_G_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 787320000000000 / 2171,
  Dcell := 38443359375,
  W_lo := 1 / 2,
  W_hi := 17 / 4,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000],
    B' := 106257 / 200,
    cert := { m := 1062, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 7538000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 3 / 250, 23 / 1000, 73 / 2000, 47 / 1000, 59 / 1000],
        ds := [27 / 500000, 2609 / 5000000, 7699 / 5000000, 28719 / 10000000, 9573 / 2500000, 3191 / 625000],
        B' := 96387 / 200,
        cert := { m := 963, r := 87 / 100, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (6 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 14), .pdd (73 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 10), .pdd (1273 / 1000) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (43 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .pdd (111 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 9), .pdd (179 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (257 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (347 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 7), .pdd (36 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (253 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (79 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (567 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .pdd (153 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (29 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (51 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (797 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (57 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 15782000000000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 253 / 4000],
        ds := [3239 / 10000000, 106 / 78125, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 53927 / 10000000],
        B' := 22837 / 50,
        cert := { m := 913, r := 12 / 25, t := 4 }
      },
      closures := [
        ((1, 13), .pdd (6 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((1, 14), .pdd (133 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((1, 15), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 11), .pdd (123 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 12), .pdd (279 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 9), .pdd (89 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 10), .pdd (132 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (609 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 8), .pdd (169 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 9), .pdd (52 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (123 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 7), .pdd (72 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (187 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (229 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (136 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((6, 6), .pdd (106 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (59 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (191 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (469 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (278 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 676630000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 253 / 4000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 53927 / 10000000],
        B' := 91049 / 200,
        cert := { m := 910, r := 49 / 100, t := 4 }
      },
      closures := [
        ((1, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((1, 14), .dmax { m := 913, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 913, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_G_i0_r9_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_tgt_sixteen_W_G (some B_mid2_sixteen_W_G) caps_16_w17_4 chain_16_G_i0_r9 = true := by
  decide +kernel

def chain_16_G_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 20469760 / 14379,
  Dcell := 1999,
  W_lo := 17 / 4,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136, 10 / 119],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000, 53641 / 5000000],
    B' := 2721 / 5,
    cert := { m := 1088, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 501810000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 33 / 2000, 27 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 29 / 400, 19 / 250, 187 / 2000],
        ds := [27 / 500000, 1919 / 10000000, 2107 / 2500000, 3177 / 2000000, 21181 / 10000000, 14121 / 5000000, 37657 / 10000000, 5021 / 1000000, 66947 / 10000000, 59319 / 5000000],
        B' := 103331 / 200,
        cert := { m := 1033, r := 31 / 100, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (123 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .pdd (33 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (1271 / 1000) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (19 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .pdd (267 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (44 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (143 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .pdd (107 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (221 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (15 / 4) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (611 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 7), .pdd (53 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 8), .pdd (83 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 9), .pdd (176 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 6), .pdd (39 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 7), .pdd (189 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 8), .pdd (369 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 6), .pdd (203 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 7), .pdd (246 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 5), .pdd (87 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 6), .pdd (119 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 16040000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 100, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 179 / 2000, 199 / 2000, 211 / 2000],
        ds := [27 / 500000, 1729 / 5000000, 2031 / 1250000, 10909 / 5000000, 29091 / 10000000, 9697 / 2500000, 25859 / 5000000, 34479 / 5000000, 11493 / 1250000, 122593 / 10000000],
        B' := 2456 / 5,
        cert := { m := 982, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (6 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 14), .pdd (147 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (38 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .pdd (99 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 9), .pdd (3 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (109 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (299 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 8), .pdd (113 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (84 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (491 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .pdd (168 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (68 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (447 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (133 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (971 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 6), .pdd (237 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 7), .pdd (457 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 8), .pdd (15 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 9), .pdd (111 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 5), .pdd (87 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 6), .pdd (108 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 7), .pdd (208 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 8), .pdd (137 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 5), .pdd (7 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 6), .pdd (867 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 7), .pdd (167 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 4), .pdd (41 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 5), .pdd (157 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 6), .pdd (97 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 665750000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 17 / 1000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200, 491 / 4000],
        ds := [27 / 500000, 5509 / 5000000, 10959 / 5000000, 1169 / 400000, 38967 / 10000000, 12989 / 2500000, 2771 / 400000, 92367 / 10000000, 123157 / 10000000, 16421 / 1000000],
        B' := 92633 / 200,
        cert := { m := 926, r := 33 / 100, t := 6 }
      },
      closures := [
        ((2, 12), .pdd (69 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 13), .pdd (41 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 14), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 9), .pdd (147 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 10), .pdd (97 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (123 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .pdd (3) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 8), .pdd (13 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 9), .pdd (171 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (453 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (143 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 7), .pdd (411 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (23 / 4) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (189 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((6, 6), .pdd (136 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (847 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (119 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (78 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (103 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 4), .pdd (717 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 5), .pdd (35 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 6), .pdd (323 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 7), .pdd (503 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 4), .pdd (56 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 5), .pdd (137 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((10, 6), .pdd (101 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 20021000000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200, 491 / 4000],
        ds := [2889 / 10000000, 6959 / 5000000, 2101 / 1000000, 14501 / 5000000, 3867 / 1000000, 1289 / 250000, 68747 / 10000000, 91663 / 10000000, 61109 / 5000000, 81479 / 5000000],
        B' := 8973 / 20,
        cert := { m := 897, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (67 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((1, 15), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 11), .pdd (121 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 12), .pdd (11 / 4) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 913, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_G_i1_r5_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_tgt_sixteen_W_G (some B_mid2_sixteen_W_G) caps_16_w8_1 chain_16_G_i1_r5 = true := by
  decide +kernel

def chain_16_G_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 3759564800 / 36073,
  Dcell := 73429,
  W_lo := 17 / 4,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153, 9 / 136],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000, 32903 / 5000000],
    B' := 54227 / 100,
    cert := { m := 1084, r := 27 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 197750000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 2 / 255, 17 / 1000, 29 / 1000, 73 / 2000, 93 / 2000, 59 / 1000, 19 / 250, 19 / 250],
        ds := [27 / 500000, 1919 / 10000000, 4549 / 5000000, 15837 / 10000000, 21117 / 10000000, 7039 / 2500000, 18771 / 5000000, 50057 / 10000000, 66743 / 10000000],
        B' := 103013 / 200,
        cert := { m := 1030, r := 13 / 100, t := 2 }
      },
      closures := [
        ((3, 12), .pdd (73 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .pdd (193 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (147 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (54 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .pdd (297 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (58 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (183 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .pdd (134 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (281 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (99 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (783 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 7), .pdd (257 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 8), .pdd (263 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 9), .pdd (232 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 6), .pdd (171 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 7), .pdd (401 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 8), .pdd (411 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 6), .pdd (253 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 7), .pdd (119 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 6594700000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 1 / 80, 49 / 2000, 73 / 2000, 1 / 20, 31 / 500, 303 / 4000, 179 / 2000, 199 / 2000],
        ds := [27 / 500000, 1427 / 2500000, 8879 / 5000000, 6711 / 2500000, 35793 / 10000000, 11931 / 2500000, 3977 / 625000, 84843 / 10000000, 28281 / 2500000],
        B' := 95133 / 200,
        cert := { m := 951, r := 33 / 100, t := 4 }
      },
      closures := [
        ((2, 13), .pdd (123 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 14), .pdd (149 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 10), .pdd (32 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (43 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .pdd (221 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 9), .pdd (97 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (277 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (371 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 7), .pdd (36 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (249 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (77 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (137 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .pdd (367 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 6), .pdd (39 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (291 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (126 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (779 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (111 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 6), .pdd (29 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 7), .pdd (271 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 8), .pdd (469 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 9), .pdd (29 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 5), .pdd (111 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 6), .pdd (132 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 7), .pdd (247 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 8), .pdd (171 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 5), .pdd (89 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 6), .pdd (53 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 7), .pdd (99 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 47904000000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000, 21 / 200],
        ds := [1959 / 10000000, 116 / 78125, 2101 / 1000000, 14547 / 5000000, 4849 / 1250000, 51723 / 10000000, 17241 / 2500000, 91953 / 10000000, 24521 / 2000000],
        B' := 905 / 2,
        cert := { m := 905, r := 0, t := 1 }
      },
      closures := [
        ((1, 14), .pdd (119 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((1, 15), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 11), .pdd (48 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 12), .pdd (111 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 9), .pdd (82 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 10), .pdd (401 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (237 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 8), .pdd (6) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 9), .pdd (153 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (467 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 7), .pdd (49 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (66 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (169 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (103 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((6, 6), .pdd (15) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (101 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (273 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (349 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (213 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 4), .pdd (164 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 5), .pdd (296 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 6), .pdd (89) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((9, 7), .pdd (120) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    }
  ]
}

theorem chain_16_G_i1_r6_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_tgt_sixteen_W_G (some B_mid2_sixteen_W_G) caps_16_w8_1 chain_16_G_i1_r6 = true := by
  decide +kernel

def chain_16_G_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 18797824000 / 6033,
  Dcell := 1101435,
  W_lo := 17 / 4,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170, 8 / 153],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000, 8307 / 2000000],
    B' := 26463 / 50,
    cert := { m := 1058, r := 13 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 19520000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 9 / 1000, 9 / 400, 73 / 2000, 93 / 2000, 59 / 1000, 303 / 4000, 19 / 250],
        ds := [27 / 500000, 2699 / 10000000, 16437 / 10000000, 21917 / 10000000, 29223 / 10000000, 7793 / 2000000, 25977 / 5000000, 69273 / 10000000],
        B' := 48171 / 100,
        cert := { m := 963, r := 21 / 50, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (61 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 14), .pdd (3 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (141 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .pdd (37 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 9), .pdd (137 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (101 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (279 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .pdd (183 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (19 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (307 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (453 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .pdd (313 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (41 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (377 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (609 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (897 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 6), .pdd (77 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 7), .pdd (86 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 8), .pdd (158 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 9), .pdd (51 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 6), .pdd (111 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 7), .pdd (99 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 8), .pdd (91 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 51189000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000, 179 / 2000],
        ds := [1689 / 10000000, 7559 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 417 / 80000, 69501 / 10000000, 92669 / 10000000],
        B' := 11131 / 25,
        cert := { m := 890, r := 12 / 25, t := 4 }
      },
      closures := [
        ((1, 14), .pdd (6 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((1, 15), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 11), .pdd (187 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 12), .pdd (54 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 9), .pdd (317 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 10), .pdd (389 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (461 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 8), .pdd (577 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 9), .pdd (739 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (453 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 7), .pdd (467 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (127 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (163 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((6, 6), .pdd (64 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (193 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (263 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (337 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (413 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 5), .pdd (261 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 6), .pdd (45) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 7), .pdd (135 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((8, 8), .pdd (461 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    }
  ]
}

theorem chain_16_G_i1_r7_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_tgt_sixteen_W_G (some B_mid2_sixteen_W_G) caps_16_w8_1 chain_16_G_i1_r7 = true := by
  decide +kernel

def chain_16_G_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 2781518336000 / 18161,
  Dcell := 27163265,
  W_lo := 17 / 4,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187, 7 / 170],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000, 13319 / 5000000],
    B' := 10331 / 20,
    cert := { m := 1033, r := 1 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 1999500000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 27 / 2000, 29 / 1000, 41 / 1000, 103 / 2000, 63 / 1000, 303 / 4000],
        ds := [27 / 500000, 1687 / 2500000, 4609 / 2000000, 30727 / 10000000, 4097 / 1000000, 54627 / 10000000, 72837 / 10000000],
        B' := 1809 / 4,
        cert := { m := 904, r := 1 / 2, t := 4 }
      },
      closures := [
        ((2, 12), .pdd (61 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 13), .pdd (37 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 14), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 10), .pdd (73 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (191 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .pdd (239 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 8), .pdd (79 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 9), .pdd (233 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (321 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (209 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 7), .pdd (53 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (87 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (103 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (709 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((6, 6), .pdd (57 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (437 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (359 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (53 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (73 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 6), .pdd (219 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 7), .pdd (841 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 8), .pdd (69 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((7, 9), .pdd (41 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    }
  ]
}

theorem chain_16_G_i1_r8_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_tgt_sixteen_W_G (some B_mid2_sixteen_W_G) caps_16_w8_1 chain_16_G_i1_r8 = true := by
  decide +kernel

def chain_16_G_i1_r9 : WIntervalChainRat := {
  r := 9,
  X := 787320000000000 / 2171,
  Dcell := 38443359375,
  W_lo := 17 / 4,
  W_hi := 8,
  initRow := {
    Rs := [1 / 272, 2 / 255, 3 / 238, 4 / 221, 5 / 204, 6 / 187],
    ds := [27 / 500000, 1919 / 10000000, 1947 / 5000000, 6747 / 10000000, 2731 / 2500000, 4287 / 2500000],
    B' := 106257 / 200,
    cert := { m := 1062, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 7538000000000000000000000000000,
      nextRow := {
        Rs := [1 / 272, 3 / 250, 23 / 1000, 73 / 2000, 47 / 1000, 59 / 1000],
        ds := [27 / 500000, 2609 / 5000000, 7699 / 5000000, 28719 / 10000000, 9573 / 2500000, 3191 / 625000],
        B' := 96387 / 200,
        cert := { m := 963, r := 87 / 100, t := 6 }
      },
      closures := [
        ((2, 13), .pdd (6 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 14), .pdd (73 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 10), .pdd (1273 / 1000) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (43 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .pdd (111 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 9), .pdd (179 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (257 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .pdd (347 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 7), .pdd (36 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (253 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (79 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (567 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .pdd (153 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (29 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (51 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (797 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (57 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 15782000000000000000000000000,
      nextRow := {
        Rs := [9 / 1000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000],
        ds := [3239 / 10000000, 106 / 78125, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6583 / 1250000],
        B' := 45693 / 100,
        cert := { m := 913, r := 43 / 50, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (6 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((1, 14), .pdd (133 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((1, 15), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 11), .pdd (123 / 50) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 12), .pdd (279 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((2, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((2, 14), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 9), .pdd (89 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 10), .pdd (132 / 25) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 11), .pdd (609 / 100) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((3, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((3, 13), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 8), .pdd (169 / 20) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 9), .pdd (52 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 10), .pdd (123 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((4, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((4, 12), .dmax { m := 913, r := 0, t := 1 }),
        ((5, 7), .pdd (72 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 8), .pdd (187 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 9), .pdd (229 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 10), .pdd (136 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((5, 11), .dmax { m := 913, r := 0, t := 1 }),
        ((6, 6), .pdd (107 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 7), .pdd (149 / 5) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 8), .pdd (77 / 2) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 9), .pdd (473 / 10) { m := 918, r := 0, t := 1 } 459 0 0 1),
        ((6, 10), .pdd (56) { m := 918, r := 0, t := 1 } 459 0 0 1)
      ]
    },
    {
      lamPrev := 692850000000000000000000000,
      nextRow := {
        Rs := [41 / 4000, 41 / 2000, 123 / 4000, 41 / 1000, 103 / 2000, 63 / 1000],
        ds := [2101 / 5000000, 6303 / 5000000, 2101 / 1000000, 14627 / 5000000, 19503 / 5000000, 6583 / 1250000],
        B' := 91087 / 200,
        cert := { m := 910, r := 87 / 100, t := 6 }
      },
      closures := [
        ((1, 13), .pdd (189 / 100) { m := 913, r := 0, t := 1 } 457 0 0 1),
        ((1, 14), .dmax { m := 913, r := 0, t := 1 }),
        ((1, 15), .dmax { m := 913, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_16_G_i1_r9_ok :
    checkWIntervalChainRat 16 (GcdShiftGen.dmaxTable 16) StagedCells.sharpM_16 NQ_sixteen_W_G facsBase16
      B_tgt_sixteen_W_G (some B_mid2_sixteen_W_G) caps_16_w8_1 chain_16_G_i1_r9 = true := by
  decide +kernel

private def Wlo_16_G (iv : Fin 2) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | _ => 17 / 4

private def Whi_16_G (iv : Fin 2) : ℚ :=
  match iv.1 with
  | 0 => 17 / 4
  | _ => 8

private def capsOf_16_G (iv : Fin 2) : List ℚ :=
  match iv.1 with
  | 0 => caps_16_w17_4
  | _ => caps_16_w8_1

private def chainOf_16_G (iv : Fin 2) (c : Fin 5) : WIntervalChainRat :=
  match iv.1, c.1 with
  | 0, 0 => chain_16_G_i0_r5
  | 0, 1 => chain_16_G_i0_r6
  | 0, 2 => chain_16_G_i0_r7
  | 0, 3 => chain_16_G_i0_r8
  | 0, _ => chain_16_G_i0_r9
  | _, 0 => chain_16_G_i1_r5
  | _, 1 => chain_16_G_i1_r6
  | _, 2 => chain_16_G_i1_r7
  | _, 3 => chain_16_G_i1_r8
  | _, _ => chain_16_G_i1_r9

private def ivList_16_G : List (Fin 2) := List.finRange 2

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` Endpoint for `n = 16` (`k = 17`):**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16` (Stage 1 `FastGenum` plugs in as a one-liner),
ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_sixteen_multirank_W_G_of_primeDivs
    (hprev : ∀ m < 16, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 16 GenumCapsLow.genumCaps16)
    (hprime_divs : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_sixteen_W_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 16 ((1 : ℝ) / (16 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 12252240 B_tgt_sixteen_W_G primes_sixteen_W_G
    457 0 0 1 modulus_sixteen_W_G primes_sixteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_sixteen_W_G.toFinset, q) = NQ_sixteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 12252240) (hpc.2.2.1.trans mod_sixteen_W_G_eq.symm)
  have hlog_ge : (B_tgt_sixteen_W_G : ℝ) ≤ Real.log ((12252240 * NQ_sixteen_W_G : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 16 → ℕ, IsCounterexample v → IsPrimitive v →
      12252240 * NQ_sixteen_W_G ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_16_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 16) (M := 2048)
    (by omega) hprev
    (D := 12252240) (N_Q := NQ_sixteen_W_G) (Q := primes_sixteen_W_G.toFinset) (facs := facsBase16)
    (tab := GcdShiftGen.dmaxTable 16) (Mn := StagedCells.sharpM_16)
    (B_tgt := B_tgt_sixteen_W_G) (B_prior := (some B_mid2_sixteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_16_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_sixteen_W_G_m2 hprev hgenum hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_16_ok sharpM_16_bound_staged
    ivList_16_G Wlo_16_G Whi_16_G capsOf_16_G (fun _ => Fin 5) chainOf_16_G
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (17 / 4 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_16_G], by norm_num [Wlo_16_G]; linarith, by norm_num [Whi_16_G]; linarith⟩
    · push Not at h0
      exact ⟨⟨1, by omega⟩, by simp [ivList_16_G], by norm_num [Wlo_16_G]; linarith, by norm_num [Whi_16_G]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk <;> interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
    have hpart := exists_dual_basis_genum_16 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_16_zero_4 a hra ha_le; omega
      · have hrow : effCapG_16 5 a ≤ 1999 := effCapG_16_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_16_G iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_16_G iv ⟨0, by omega⟩).Dcell = 1999 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 16) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_16 6 a ≤ 73429 := effCapG_16_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_16_G iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_16_G iv ⟨1, by omega⟩).Dcell = 73429 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 16) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_16 7 a ≤ 1101435 := effCapG_16_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_16_G iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_16_G iv ⟨2, by omega⟩).Dcell = 1101435 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 16) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_16 8 a ≤ 27163265 := effCapG_16_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_16_G iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_16_G iv ⟨3, by omega⟩).Dcell = 27163265 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 16) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_16 9 a ≤ 38443359375 := effCapG_16_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_16_G iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_16_G iv ⟨4, by omega⟩).Dcell = 38443359375 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_16_G iv ⟨4, by omega⟩).r = 9 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      have hDc_eq : (chainOf_16_G iv ⟨4, by omega⟩).Dcell = 38443359375 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 9),
          ((Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 16) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 9) (s : Fin 16) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_16_G ⟨0, hiv⟩ ⟨0, hck⟩ = chain_16_G_i0_r5 from rfl]; dsimp only [chain_16_G_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (3127 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_G ⟨0, hiv⟩ ⟨1, hck⟩ = chain_16_G_i0_r6 from rfl]; dsimp only [chain_16_G_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (1211 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_G ⟨0, hiv⟩ ⟨2, hck⟩ = chain_16_G_i0_r7 from rfl]; dsimp only [chain_16_G_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (373 / 2) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_G ⟨0, hiv⟩ ⟨3, hck⟩ = chain_16_G_i0_r8 from rfl]; dsimp only [chain_16_G_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (1427 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_G ⟨0, hiv⟩ ⟨4, hck⟩ = chain_16_G_i0_r9 from rfl]; dsimp only [chain_16_G_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (2171 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_16_G ⟨1, hiv⟩ ⟨0, hck⟩ = chain_16_G_i1_r5 from rfl]; dsimp only [chain_16_G_i1_r5]
        exact MultiRankShapeCert.directW (by omega) (14379 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r5_w17_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_G ⟨1, hiv⟩ ⟨1, hck⟩ = chain_16_G_i1_r6 from rfl]; dsimp only [chain_16_G_i1_r6]
        exact MultiRankShapeCert.directW (by omega) (36073 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r6_w17_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_G ⟨1, hiv⟩ ⟨2, hck⟩ = chain_16_G_i1_r7 from rfl]; dsimp only [chain_16_G_i1_r7]
        exact MultiRankShapeCert.directW (by omega) (18099 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r7_w17_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_G ⟨1, hiv⟩ ⟨3, hck⟩ = chain_16_G_i1_r8 from rfl]; dsimp only [chain_16_G_i1_r8]
        exact MultiRankShapeCert.directW (by omega) (18161 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCertsLow.directW_16_r8_w17_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_16_G ⟨1, hiv⟩ ⟨4, hck⟩ = chain_16_G_i1_r9 from rfl]; dsimp only [chain_16_G_i1_r9]
        exact MultiRankShapeCert.schurW (by omega) (2171 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_sixteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w17_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_16_G, caps_16_w17_4] using hRle) (by simpa [capsOf_16_G, caps_16_w17_4] using hcap_ne) s hs
      simpa [Whi_16_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNatDyadic caps_16_w8_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_16_G, caps_16_w8_1] using hRle) (by simpa [capsOf_16_G, caps_16_w8_1] using hcap_ne) s hs
      simpa [Whi_16_G] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_16_G_i0_r5_ok
      · exact chain_16_G_i0_r6_ok
      · exact chain_16_G_i0_r7_ok
      · exact chain_16_G_i0_r8_ok
      · exact chain_16_G_i0_r9_ok
    · interval_cases ck
      · exact chain_16_G_i1_r5_ok
      · exact chain_16_G_i1_r6_ok
      · exact chain_16_G_i1_r7_ok
      · exact chain_16_G_i1_r8_ok
      · exact chain_16_G_i1_r9_ok

end LonelyRunner.SeventeenWCerts
