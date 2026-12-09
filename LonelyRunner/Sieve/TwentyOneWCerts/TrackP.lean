module

public import LonelyRunner.Sieve.FlagDispatch
public import LonelyRunner.Sieve.StagedCells
public import LonelyRunner.Sieve.SchurShapeWCerts20
public import LonelyRunner.Sieve.RelationCaps
public import LonelyRunner.Sieve.Bounds20_21

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 21` (`n = 20`) Certificates

Generated deterministically by `scripts/emit_multirank_w_certs.py`.
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 128,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 999.0000`
- **Track `P` (pure-kernel, zero `GenumCaps`):** `144` primes `[23..919]`, `ln(D · ∏ Q) = 850.1464 > B_tgt = 850.1200` across `1` `W`-intervals.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.TwentyOneWCerts.TrackP

open scoped BigOperators Matrix
open LonelyRunner.FlagDispatch
open LonelyRunner.WeightedRounding
open LonelyRunner.SchurShapeW
open LonelyRunner.SchurShapeWCerts
open LonelyRunner.RppWSlice
open LonelyRunner.RelationCaps

/-! ## §1  Base Parameters (`D = 232792560`, `M_20`) and Profile Row Caps -/

def facsBase20 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]

theorem checkDvdFacs_20_ok : PddWaste.checkDvdFacs 232792560 facsBase20 = true := by
  decide +kernel

private theorem checkDvdFacs_one_ok : PddWaste.checkDvdFacs 1 [] = true := by
  decide +kernel

private theorem baseLcm_20_dvd_ce (v : Fin 20 → ℕ) (hv : IsCounterexample v) :
    232792560 ∣ speedProd v := by
  rw [← baseLcm_twenty]
  exact WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv

private theorem sharpM_20_bound_staged : ∀ x : ℝ, 0 < x → x ≤ 1 →
    x ^ 2 / (Staged.speedWeight x) ^ 20 ≤ (StagedCells.sharpM_20 : ℝ) := by
  intro x hx0 hx1
  simpa [Staged.speedWeight, WeightedRounding.speedWeight] using StagedCells.sharpM_20_bound x hx0 hx1

private theorem scCap20_P_rowCap_4 : ∀ a, 5 ≤ a → a ≤ 20 → scCap20 4 a ≤ 169 := by
  decide +kernel
private theorem scCap20_P_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 20 → scCap20 5 a ≤ 3210 := by
  decide +kernel
private theorem scCap20_P_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 20 → scCap20 6 a ≤ 60980 := by
  decide +kernel
private theorem scCap20_P_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 20 → scCap20 7 a ≤ 1158617 := by
  decide +kernel
private theorem scCap20_P_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 20 → scCap20 8 a ≤ 22013712 := by
  decide +kernel
private theorem scCap20_P_rowCap_9 : ∀ a, 10 ≤ a → a ≤ 20 → scCap20 9 a ≤ 418260521 := by
  decide +kernel
private theorem scCap20_P_rowCap_10 : ∀ a, 11 ≤ a → a ≤ 20 → scCap20 10 a ≤ 7946949897 := by
  decide +kernel
private theorem scCap20_P_rowCap_11 : ∀ a, 12 ≤ a → a ≤ 20 → scCap20 11 a ≤ 116490258898219 := by
  decide +kernel

private theorem schurWJensen_20_r10_w1_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((3361 / 100 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 9, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (1 / 2 : ℚ)) (H_val := (3361 / 100 : ℚ))
    (u0Num := 0) (u0Den := 1) (s2_lo_num := 1) (s2_lo_den := 1) (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW

private theorem schurWJensen_20_r11_w1_2 :
    ∀ (u : Fin 20 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1137 / 50 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / 20) ≤
        (∑ i : Fin 20, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 20) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (1 / 2 : ℚ)) (H_val := (1137 / 50 : ℚ))
    (u0Num := 0) (u0Den := 1) (s2_lo_num := 1) (s2_lo_den := 1) (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_20_c1 (by decide +kernel) u hu0 hu hW


/-- Unconditional `H₀ = 2217` `r = 0` shape inequality for any `n = 20` counterexample,
reusing the exact Bernstein brackets of `Bounds20_21.lean` (`ellipsoid_speed_product_bound_twenty`). -/
theorem h0_shape_twenty_2217 (v : Fin 20 → ℕ) (hv : IsCounterexample v)
    (k₀ : Fin 20) (hmax : ∀ k, v k ≤ v k₀) :
    let u : Fin 20 → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    let q : Fin 20 → ℝ := fun i => Staged.speedWeight (u i)
    ((2217 : ℚ) : ℝ) * (∏ i : Fin 20, u i) ^ ((2 : ℝ) / (20 : ℝ)) ≤
      (∑ i : Fin 20, u i ^ 2 / q i) * (∏ i : Fin 20, q i) := by
  refine h0_shape_of_ellipsoid_certs (n := 20) (K := 11) (p₁ := 199) (p₂ := 4) (pm := 1)
    (Cm := 71552146828456611214004828941703035) (Cp := 6132045515325644423707348761115537129248306316993786485460746329663822420858234489) (H₀ := 2217)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) hmid_twenty hpair_twenty (by norm_num)
    hv.1 hv.2 k₀ hmax

/-! ## §2  Unconditional Prime-Free Multi-Rank Log Bound (`< 999.0000`) -/

def B_pf_twenty_W : ℚ := 999

def caps_20_w10_1_pairs : List (ℕ × ℕ) :=
  [(3, 400), (59, 4000), (89, 4000), (59, 2000), (37, 1000), (179, 4000), (53, 1000), (247, 4000), (57, 800), (163, 2000), (371, 4000), (421, 4000), (239, 2000), (17, 125), (623, 4000), (9, 50), (423, 2000), (32, 125), (0, 1)]
def caps_20_w10_1 : List ℚ := ratCapsToList caps_20_w10_1_pairs
theorem caps_20_w10_1_ok : checkRatCapsNat 20 128 10 1 caps_20_w10_1_pairs = true := by
  decide +kernel

def chain_20_pf_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 135200 / 401,
  Dcell := 169,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21, 5 / 42],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000, 510153 / 25000000],
    B' := 20279 / 20,
    cert := { m := 2027, r := 9 / 10, t := 6 }
  },
  steps := [
    {
      lamPrev := 86975000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 21 / 2000, 13 / 1000, 13 / 1000, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21, 5 / 42],
        ds := [459 / 5000000, 153 / 1250000, 51 / 312500, 2177 / 10000000, 2903 / 10000000, 2827 / 5000000, 4081 / 5000000, 1459 / 1250000, 16669 / 10000000, 11969 / 5000000, 6957 / 2000000, 51493 / 10000000, 39127 / 5000000, 61643 / 5000000, 204061 / 10000000],
        B' := 99887 / 100,
        cert := { m := 1997, r := 37 / 50, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1998, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1998, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1998, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1998, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1998, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1998, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1998, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1998, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1998, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1998, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_pf_i0_r4_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 1 []
      B_pf_twenty_W none caps_20_w10_1 chain_20_pf_i0_r4 = true := by
  decide +kernel

def chain_20_pf_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 171200000 / 21691,
  Dcell := 3210,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000],
    B' := 100657 / 100,
    cert := { m := 2013, r := 7 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 33712000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 21 / 2000, 13 / 1000, 13 / 1000, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21],
        ds := [459 / 5000000, 153 / 1250000, 51 / 312500, 2177 / 10000000, 2903 / 10000000, 2827 / 5000000, 4081 / 5000000, 1459 / 1250000, 16669 / 10000000, 11969 / 5000000, 6957 / 2000000, 51493 / 10000000, 39127 / 5000000, 61643 / 5000000],
        B' := 24787 / 25,
        cert := { m := 1982, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1998, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1998, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1998, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1998, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1998, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1998, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1998, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1998, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1998, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1998, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_pf_i0_r5_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 1 []
      B_pf_twenty_W none caps_20_w10_1 chain_20_pf_i0_r5 = true := by
  decide +kernel

def chain_20_pf_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 1951360000 / 10529,
  Dcell := 60980,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000],
    B' := 99417 / 100,
    cert := { m := 1988, r := 17 / 50, t := 4 }
  },
  steps := []
}

theorem chain_20_pf_i0_r6_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 1 []
      B_pf_twenty_W none caps_20_w10_1 chain_20_pf_i0_r6 = true := by
  decide +kernel

def chain_20_pf_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 4634468000 / 1061,
  Dcell := 1158617,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000],
    B' := 48863 / 50,
    cert := { m := 1954, r := 13 / 25, t := 6 }
  },
  steps := []
}

theorem chain_20_pf_i0_r7_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 1 []
      B_pf_twenty_W none caps_20_w10_1 chain_20_pf_i0_r7 = true := by
  decide +kernel

def chain_20_pf_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 234812928000 / 2273,
  Dcell := 22013712,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000],
    B' := 95621 / 100,
    cert := { m := 1912, r := 21 / 50, t := 4 }
  },
  steps := []
}

theorem chain_20_pf_i0_r8_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 1 []
      B_pf_twenty_W none caps_20_w10_1 chain_20_pf_i0_r8 = true := by
  decide +kernel

def chain_20_pf_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 4780120240000 / 1949,
  Dcell := 418260521,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000],
    B' := 93127 / 100,
    cert := { m := 1862, r := 27 / 50, t := 4 }
  },
  steps := []
}

theorem chain_20_pf_i0_r9_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 1 []
      B_pf_twenty_W none caps_20_w10_1 chain_20_pf_i0_r9 = true := by
  decide +kernel

def chain_20_pf_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 1271511983520000 / 3361,
  Dcell := 7946949897,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000],
    B' := 92131 / 100,
    cert := { m := 1842, r := 31 / 50, t := 4 }
  },
  steps := []
}

theorem chain_20_pf_i0_r10_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 1 []
      B_pf_twenty_W none caps_20_w10_1 chain_20_pf_i0_r10 = true := by
  decide +kernel

def chain_20_pf_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 9319220711857520000 / 1137,
  Dcell := 116490258898219,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000],
    B' := 47859 / 50,
    cert := { m := 1914, r := 9 / 25, t := 4 }
  },
  steps := []
}

theorem chain_20_pf_i0_r11_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 1 []
      B_pf_twenty_W none caps_20_w10_1 chain_20_pf_i0_r11 = true := by
  decide +kernel

private def Wlo_20_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_20_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 10

private def capsOf_20_pf (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_20_w10_1

private def chainOf_20_pf (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_20_pf_i0_r4
  | _, 1 => chain_20_pf_i0_r5
  | _, 2 => chain_20_pf_i0_r6
  | _, 3 => chain_20_pf_i0_r7
  | _, 4 => chain_20_pf_i0_r8
  | _, 5 => chain_20_pf_i0_r9
  | _, 6 => chain_20_pf_i0_r10
  | _, _ => chain_20_pf_i0_r11

private def ivList_20_pf : List (Fin 1) := List.finRange 1

/-- **Unconditional Prime-Free Multi-Rank `W`-Sliced Log Bound for `n = 20` (`k = 21`):**
Proves `Real.log (speedProd v : ℝ) < 999.0000` with ZERO `GenumCaps` and ZERO `hcell`/`hcoloop`. -/
theorem log_speedProd_lt_twenty_multirank_W
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 20 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_pf_twenty_W : ℝ) := by
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 20) (M := 128)
    (by omega) hprev v hv hprim
    (D := 1) (N_Q := 1) (Q := ∅) (facs := [])
    (tab := GcdShiftGen.dmaxTable 20) (Mn := StagedCells.sharpM_20)
    (B_mid := B_pf_twenty_W) (B_prior := none)
    (by omega) (by intro q hq; simp at hq) (by simp)
    checkDvdFacs_one_ok (by simp) GcdShiftGen.checkDmaxTable_20_ok sharpM_20_bound_staged
    (fun _ h => by cases h)
    ivList_20_pf Wlo_20_pf Whi_20_pf capsOf_20_pf (fun _ => Fin 8) chainOf_20_pf
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_20_pf], by norm_num [Wlo_20_pf]; linarith, by norm_num [Whi_20_pf]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 20 := by
      have h := LonelyRunner.rieszDelta_twenty_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 20) (r_hi := 11) (by omega) hδ
      scCap20 116490258898219 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap20 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap20 r a ≤ (chainOf_20_pf iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap20 4 a ≤ 169 := scCap20_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 5 a ≤ 3210 := scCap20_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 6 a ≤ 60980 := scCap20_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 7 a ≤ 1158617 := scCap20_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 8 a ≤ 22013712 := scCap20_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 9 a ≤ 418260521 := scCap20_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 10 a ≤ 7946949897 := scCap20_P_rowCap_10 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 11 a ≤ 116490258898219 := scCap20_P_rowCap_11 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_20_pf iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 20) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_20_pf iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_20_pf iv ⟨7, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨7, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_20_pf ⟨0, hiv⟩ ⟨0, hck⟩ = chain_20_pf_i0_r4 from rfl]; dsimp only [chain_20_pf_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (802) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_pf ⟨0, hiv⟩ ⟨1, hck⟩ = chain_20_pf_i0_r5 from rfl]; dsimp only [chain_20_pf_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (65073 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_pf ⟨0, hiv⟩ ⟨2, hck⟩ = chain_20_pf_i0_r6 from rfl]; dsimp only [chain_20_pf_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (10529 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_pf ⟨0, hiv⟩ ⟨3, hck⟩ = chain_20_pf_i0_r7 from rfl]; dsimp only [chain_20_pf_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2122 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_pf ⟨0, hiv⟩ ⟨4, hck⟩ = chain_20_pf_i0_r8 from rfl]; dsimp only [chain_20_pf_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (6819 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_pf ⟨0, hiv⟩ ⟨5, hck⟩ = chain_20_pf_i0_r9 from rfl]; dsimp only [chain_20_pf_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (13643 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_pf ⟨0, hiv⟩ ⟨6, hck⟩ = chain_20_pf_i0_r10 from rfl]; dsimp only [chain_20_pf_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (3361 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_pf ⟨0, hiv⟩ ⟨7, hck⟩ = chain_20_pf_i0_r11 from rfl]; dsimp only [chain_20_pf_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (1137 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_20_w10_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_20_pf, caps_20_w10_1] using hRle) (by simpa [capsOf_20_pf, caps_20_w10_1] using hcap_ne) s hs
      simpa [Whi_20_pf] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_20_pf_i0_r4_ok
      · exact chain_20_pf_i0_r5_ok
      · exact chain_20_pf_i0_r6_ok
      · exact chain_20_pf_i0_r7_ok
      · exact chain_20_pf_i0_r8_ok
      · exact chain_20_pf_i0_r9_ok
      · exact chain_20_pf_i0_r10_ok
      · exact chain_20_pf_i0_r11_ok

/-! ## §3  Track `P` (Pure-Kernel, Zero `GenumCaps`, `144` primes, `B_tgt = 850.1200`) -/

def B_tgt_twenty_W_P : ℚ := 21253 / 25
def primes_twenty_W_P : List ℕ := [
  23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
  269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
  461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
  571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769,
  773, 787, 797, 809, 811, 827, 829, 839, 857, 859, 881, 883, 887, 907, 911, 919
]
def NQ_twenty_W_P : ℕ := 7029611345936724391446356565031269659832824439871278961174392102253232071382398662966192515011056666880341083454812796260906037290332227305908188187146447408229530526830056896935670334617439057015132283946859361812055396382316722725869369210913629903678432176096961126350945762426068945642673984913071838585872775087475507018514270353257368696111165926473231653
def modulus_twenty_W_P : ℕ := 1636441221025655669099239447446435744162812373388201099845927343927311662171211323692477149022262309788141814490619515162334744340271902445044270253047580587067117478938917629983310852511650258726538603118636294796194614585654248614165308684193763844169855643059982388823720122456316400592658922193315370768312103146917647216137904392066887197631580360608475367974901680

theorem primes_twenty_W_P_primeCert_ok :
    StagedCells.checkPrimeCert 232792560 B_tgt_twenty_W_P primes_twenty_W_P
      851 16 55 1000 modulus_twenty_W_P = true := by
  decide +kernel

private theorem mod_twenty_W_P_eq : 232792560 * NQ_twenty_W_P = modulus_twenty_W_P := by
  decide +kernel

def B_mid0_twenty_W_P : ℚ := 954

def chain_20_P_m0_r0 : WIntervalChainRat := {
  r := 0,
  X := 1600 / 2217,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21, 5 / 42, 16 / 105, 17 / 84, 2 / 7, 19 / 42],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000, 510153 / 25000000, 723737 / 20000000, 27713 / 390625, 8134107 / 50000000, 12300357 / 25000000],
    B' := 103739 / 100,
    cert := { m := 2074, r := 39 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 2504500000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 21 / 2000, 13 / 1000, 1 / 50, 1 / 40, 31 / 1000, 37 / 1000, 89 / 2000, 109 / 2000, 109 / 2000, 67 / 1000, 13 / 168, 2 / 21, 5 / 42, 16 / 105, 17 / 84, 2 / 7, 19 / 42],
        ds := [2267 / 100000000, 9831 / 100000000, 23783 / 100000000, 31711 / 100000000, 5753 / 10000000, 76707 / 100000000, 25569 / 25000000, 8523 / 6250000, 2841 / 1562500, 242433 / 100000000, 80811 / 25000000, 129311 / 25000000, 689659 / 100000000, 1232869 / 100000000, 510153 / 25000000, 723737 / 20000000, 27713 / 390625, 8134107 / 50000000, 12300357 / 25000000],
        B' := 101821 / 100,
        cert := { m := 2036, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 18), .dmax { m := 1908, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1908, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1908, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1908, r := 0, t := 1 }),
        ((5, 13), .pdd (7850000) { m := 2074, r := 7 / 10, t := 2 } 1038 2 3 10),
        ((5, 14), .pdd (3620000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((5, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((6, 12), .pdd (54000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((6, 13), .pdd (21600000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((6, 14), .pdd (9930000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((7, 10), .pdd (1550000000) { m := 2074, r := 39 / 50, t := 4 } 1038 8 76 1000),
        ((7, 11), .pdd (401000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((7, 12), .pdd (133000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((7, 13), .pdd (53200000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((8, 10), .pdd (3750000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((8, 11), .pdd (971000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((8, 12), .pdd (322000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((9, 9), .pdd (43400000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((9, 10), .pdd (8000000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((9, 11), .pdd (2070000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((10, 8), .pdd (686000000000) { m := 2074, r := 0, t := 1 } 1038 1 6 10),
        ((10, 9), .pdd (77800000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((10, 10), .pdd (14300000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((11, 8), .pdd (2370000000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((11, 9), .pdd (269000000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((12, 7), .pdd (64100000000000) { m := 2074, r := 0, t := 1 } 1038 1 6 10),
        ((12, 8), .pdd (3500000000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1)
      ]
    },
    {
      lamPrev := 367870000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 13 / 1000, 7 / 500, 21 / 1000, 61 / 2000, 37 / 1000, 89 / 2000, 101 / 2000, 109 / 2000, 133 / 2000, 67 / 1000, 13 / 168, 2 / 21, 5 / 42, 16 / 105, 17 / 84, 2 / 7, 19 / 42],
        ds := [2267 / 100000000, 4629 / 25000000, 1543 / 6250000, 16459 / 50000000, 62683 / 100000000, 41789 / 50000000, 55719 / 50000000, 18573 / 12500000, 6191 / 3125000, 5283 / 2000000, 352201 / 100000000, 234801 / 50000000, 78267 / 12500000, 1232869 / 100000000, 510153 / 25000000, 723737 / 20000000, 27713 / 390625, 8134107 / 50000000, 12300357 / 25000000],
        B' := 50353 / 50,
        cert := { m := 2014, r := 3 / 25, t := 2 }
      },
      closures := [
        ((2, 17), .dmax { m := 1908, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1908, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1908, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1908, r := 0, t := 1 }),
        ((4, 14), .pdd (540000) { m := 2036, r := 0, t := 1 } 1019 1 7 10),
        ((4, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1908, r := 0, t := 1 }),
        ((5, 12), .pdd (5810000) { m := 2036, r := 2 / 5, t := 2 } 1019 4 197 1000),
        ((5, 13), .pdd (2550000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((5, 14), .pdd (1270000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((5, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((6, 11), .pdd (30800000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((6, 12), .pdd (11400000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((6, 13), .pdd (5030000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((6, 14), .pdd (2510000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((7, 10), .pdd (251000000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((7, 11), .pdd (74800000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((7, 12), .pdd (27800000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((7, 13), .pdd (12200000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((8, 9), .pdd (2550000000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((8, 10), .pdd (559000000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((8, 11), .pdd (166000000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((8, 12), .pdd (61900000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((9, 8), .pdd (43200000000) { m := 2036, r := 0, t := 1 } 1019 2 39 100),
        ((9, 9), .pdd (6130000000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((9, 10), .pdd (1340000000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((9, 11), .pdd (400000000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((11, 7), .pdd (2530000000000) { m := 2036, r := 0, t := 1 } 1019 4 19 100),
        ((11, 8), .pdd (186000000000) { m := 2036, r := 0, t := 1 } 1019 0 0 1),
        ((11, 9), .pdd (26300000000) { m := 2036, r := 0, t := 1 } 1019 0 0 1)
      ]
    },
    {
      lamPrev := 120620000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 13 / 1000, 33 / 2000, 1 / 40, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 23 / 400, 67 / 1000, 67 / 1000, 21 / 250, 2 / 21, 5 / 42, 16 / 105, 17 / 84, 2 / 7, 19 / 42],
        ds := [2267 / 100000000, 2023 / 10000000, 7053 / 20000000, 2351 / 5000000, 31347 / 50000000, 10449 / 12500000, 3483 / 3125000, 148609 / 100000000, 99073 / 50000000, 52839 / 20000000, 17613 / 5000000, 5871 / 1250000, 392643 / 50000000, 130881 / 12500000, 510153 / 25000000, 723737 / 20000000, 27713 / 390625, 8134107 / 50000000, 12300357 / 25000000],
        B' := 99839 / 100,
        cert := { m := 1996, r := 39 / 50, t := 6 }
      },
      closures := [
        ((4, 14), .pdd (245000) { m := 2014, r := 0, t := 1 } 1008 0 0 1),
        ((4, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1908, r := 0, t := 1 }),
        ((5, 12), .pdd (2220000) { m := 2014, r := 0, t := 1 } 1008 1 9 10),
        ((5, 13), .pdd (1030000) { m := 2014, r := 0, t := 1 } 1008 0 0 1),
        ((5, 14), .pdd (537000) { m := 2014, r := 0, t := 1 } 1008 0 0 1),
        ((5, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((9, 8), .pdd (12100000000) { m := 2014, r := 0, t := 1 } 1008 0 0 1),
        ((9, 9), .pdd (1950000000) { m := 2014, r := 0, t := 1 } 1008 0 0 1),
        ((9, 10), .pdd (472000000) { m := 2014, r := 0, t := 1 } 1008 0 0 1),
        ((9, 11), .pdd (152000000) { m := 2014, r := 0, t := 1 } 1008 0 0 1),
        ((10, 7), .pdd (390000000000) { m := 2014, r := 0, t := 1 } 1008 16 58 1000),
        ((10, 8), .pdd (34000000000) { m := 2014, r := 0, t := 1 } 1008 0 0 1),
        ((10, 9), .pdd (5490000000) { m := 2014, r := 0, t := 1 } 1008 0 0 1),
        ((10, 10), .pdd (1330000000) { m := 2014, r := 0, t := 1 } 1008 0 0 1),
        ((11, 7), .pdd (734000000000) { m := 2014, r := 0, t := 1 } 1008 0 0 1),
        ((11, 8), .pdd (64100000000) { m := 2014, r := 0, t := 1 } 1008 0 0 1),
        ((11, 9), .pdd (10300000000) { m := 2014, r := 0, t := 1 } 1008 0 0 1),
        ((13, 6), .pdd (86900000000000) { m := 2014, r := 0, t := 1 } 1008 1 9 10),
        ((13, 7), .pdd (2840000000000) { m := 2014, r := 0, t := 1 } 1008 0 0 1)
      ]
    },
    {
      lamPrev := 50730000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 3 / 400, 13 / 1000, 33 / 2000, 1 / 40, 67 / 2000, 21 / 500, 93 / 2000, 109 / 2000, 133 / 2000, 67 / 1000, 151 / 2000, 21 / 250, 2 / 21, 5 / 42, 16 / 105, 17 / 84, 2 / 7, 19 / 42],
        ds := [4899 / 100000000, 8799 / 50000000, 1157 / 3125000, 24683 / 50000000, 69993 / 100000000, 3733 / 4000000, 62217 / 50000000, 20739 / 12500000, 221217 / 100000000, 294957 / 100000000, 98319 / 25000000, 524369 / 100000000, 699159 / 100000000, 233053 / 25000000, 510153 / 25000000, 723737 / 20000000, 27713 / 390625, 8134107 / 50000000, 12300357 / 25000000],
        B' := 49231 / 50,
        cert := { m := 1969, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1908, r := 0, t := 1 }),
        ((6, 10), .pdd (20300000) { m := 1996, r := 39 / 50, t := 4 } 999 16 38 1000),
        ((6, 11), .pdd (6970000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((6, 12), .pdd (2910000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((6, 13), .pdd (1410000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((6, 14), .pdd (764000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((7, 9), .pdd (168000000) { m := 1996, r := 7 / 10, t := 2 } 999 2 3 10),
        ((7, 10), .pdd (44000000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((7, 11), .pdd (15100000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((7, 12), .pdd (6310000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((7, 13), .pdd (3060000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((8, 8), .pdd (2530000000) { m := 1996, r := 7 / 10, t := 2 } 999 1 61 100),
        ((8, 9), .pdd (450000000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((8, 10), .pdd (118000000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((8, 11), .pdd (40600000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((8, 12), .pdd (17000000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((10, 7), .pdd (91500000000) { m := 1996, r := 39 / 50, t := 4 } 999 16 38 1000),
        ((10, 8), .pdd (9140000000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((10, 9), .pdd (1630000000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((10, 10), .pdd (428000000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((12, 6), .pdd (14400000000000) { m := 1996, r := 7 / 10, t := 2 } 999 4 15 100),
        ((12, 7), .pdd (568000000000) { m := 1996, r := 0, t := 1 } 999 0 0 1),
        ((12, 8), .pdd (56700000000) { m := 1996, r := 0, t := 1 } 999 0 0 1)
      ]
    },
    {
      lamPrev := 12797000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 21 / 2000, 13 / 1000, 41 / 2000, 59 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 119 / 2000, 67 / 1000, 9 / 125, 21 / 250, 21 / 250, 2 / 21, 5 / 42, 16 / 105, 17 / 84, 2 / 7, 19 / 42],
        ds := [4899 / 100000000, 6717 / 25000000, 2239 / 6250000, 5233 / 10000000, 34887 / 50000000, 93033 / 100000000, 31011 / 25000000, 165393 / 100000000, 55131 / 25000000, 18377 / 6250000, 392043 / 100000000, 130681 / 25000000, 348483 / 50000000, 929289 / 100000000, 510153 / 25000000, 723737 / 20000000, 27713 / 390625, 8134107 / 50000000, 12300357 / 25000000],
        B' := 19609 / 20,
        cert := { m := 1960, r := 9 / 10, t := 6 }
      },
      closures := [
        ((2, 16), .dmax { m := 1908, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1908, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1908, r := 0, t := 1 }),
        ((4, 13), .pdd (103000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((4, 14), .pdd (59000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((4, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1908, r := 0, t := 1 }),
        ((5, 11), .pdd (972000) { m := 1969, r := 0, t := 1 } 985 1 3 10),
        ((5, 12), .pdd (441000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((5, 13), .pdd (228000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((5, 14), .pdd (131000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((5, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((6, 10), .pdd (6100000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((6, 11), .pdd (2310000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((6, 12), .pdd (1050000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((6, 13), .pdd (543000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((6, 14), .pdd (311000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((7, 9), .pdd (47500000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((7, 10), .pdd (14100000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((7, 11), .pdd (5360000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((7, 12), .pdd (2430000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((7, 13), .pdd (1260000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((8, 8), .pdd (451000000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((8, 9), .pdd (94400000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((8, 10), .pdd (28000000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((8, 11), .pdd (10600000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((8, 12), .pdd (4820000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((9, 7), .pdd (9220000000) { m := 1969, r := 1 / 5, t := 2 } 985 8 47 1000),
        ((9, 8), .pdd (1140000000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((9, 9), .pdd (239000000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((9, 10), .pdd (70800000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((9, 11), .pdd (26900000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((10, 7), .pdd (20100000000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((10, 8), .pdd (2480000000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((10, 9), .pdd (519000000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((10, 10), .pdd (154000000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((11, 6), .pdd (919000000000) { m := 1969, r := 0, t := 1 } 985 1 38 100),
        ((11, 7), .pdd (48900000000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((11, 8), .pdd (6050000000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((11, 9), .pdd (1270000000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((12, 6), .pdd (1530000000000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((12, 7), .pdd (81600000000) { m := 1969, r := 0, t := 1 } 985 0 0 1),
        ((12, 8), .pdd (10100000000) { m := 1969, r := 0, t := 1 } 985 0 0 1)
      ]
    },
    {
      lamPrev := 8432200000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 21 / 2000, 13 / 1000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 8 / 125, 67 / 1000, 31 / 400, 21 / 250, 21 / 250, 12 / 125, 5 / 42, 16 / 105, 17 / 84, 2 / 7, 19 / 42],
        ds := [639 / 10000000, 1311 / 5000000, 437 / 1250000, 5317 / 10000000, 709 / 1000000, 4727 / 5000000, 6303 / 5000000, 16809 / 10000000, 5603 / 2500000, 29883 / 10000000, 7969 / 2000000, 53127 / 10000000, 70837 / 10000000, 1889 / 200000, 198233 / 10000000, 90467 / 2500000, 177363 / 2500000, 1626821 / 10000000, 2460071 / 5000000],
        B' := 4884 / 5,
        cert := { m := 1953, r := 3 / 5, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1908, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1908, r := 0, t := 1 }),
        ((5, 11), .pdd (699000) { m := 1960, r := 0, t := 1 } 981 0 0 1),
        ((5, 12), .pdd (325000) { m := 1960, r := 0, t := 1 } 981 0 0 1),
        ((5, 13), .pdd (172000) { m := 1960, r := 0, t := 1 } 981 0 0 1),
        ((5, 14), .pdd (100000) { m := 1960, r := 0, t := 1 } 981 0 0 1),
        ((5, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((9, 7), .pdd (4660000000) { m := 1960, r := 9 / 10, t := 2 } 981 2 27 100),
        ((9, 8), .pdd (615000000) { m := 1960, r := 0, t := 1 } 981 0 0 1),
        ((9, 9), .pdd (135000000) { m := 1960, r := 0, t := 1 } 981 0 0 1),
        ((9, 10), .pdd (41700000) { m := 1960, r := 0, t := 1 } 981 0 0 1),
        ((9, 11), .pdd (16300000) { m := 1960, r := 0, t := 1 } 981 0 0 1),
        ((11, 6), .pdd (403000000000) { m := 1960, r := 9 / 10, t := 2 } 981 1 55 100),
        ((11, 7), .pdd (23500000000) { m := 1960, r := 0, t := 1 } 981 0 0 1),
        ((11, 8), .pdd (3090000000) { m := 1960, r := 0, t := 1 } 981 0 0 1),
        ((11, 9), .pdd (679000000) { m := 1960, r := 0, t := 1 } 981 0 0 1),
        ((14, 5), .pdd (317000000000000) { m := 1960, r := 9 / 10, t := 2 } 981 2 27 100),
        ((14, 6), .pdd (4410000000000) { m := 1960, r := 0, t := 1 } 981 0 0 1)
      ]
    },
    {
      lamPrev := 5851000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 21 / 2000, 13 / 1000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 83 / 1000, 21 / 250, 21 / 250, 41 / 400, 5 / 42, 16 / 105, 17 / 84, 2 / 7, 19 / 42],
        ds := [999 / 10000000, 617 / 2500000, 3291 / 10000000, 2739 / 5000000, 1461 / 2000000, 487 / 500000, 12987 / 10000000, 4329 / 2500000, 1443 / 625000, 481 / 156250, 20523 / 5000000, 54729 / 10000000, 18243 / 2500000, 121981 / 10000000, 81321 / 5000000, 90467 / 2500000, 177363 / 2500000, 1626821 / 10000000, 2460071 / 5000000],
        B' := 48499 / 50,
        cert := { m := 1939, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1908, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1908, r := 0, t := 1 }),
        ((9, 7), .pdd (2720000000) { m := 1953, r := 0, t := 1 } 977 0 0 1),
        ((9, 8), .pdd (379000000) { m := 1953, r := 0, t := 1 } 977 0 0 1),
        ((9, 9), .pdd (86900000) { m := 1953, r := 0, t := 1 } 977 0 0 1),
        ((9, 10), .pdd (27700000) { m := 1953, r := 0, t := 1 } 977 0 0 1),
        ((9, 11), .pdd (11100000) { m := 1953, r := 0, t := 1 } 977 0 0 1),
        ((11, 6), .pdd (192000000000) { m := 1953, r := 3 / 5, t := 2 } 977 1 2 10),
        ((11, 7), .pdd (12100000000) { m := 1953, r := 0, t := 1 } 977 0 0 1),
        ((11, 8), .pdd (1690000000) { m := 1953, r := 0, t := 1 } 977 0 0 1),
        ((11, 9), .pdd (388000000) { m := 1953, r := 0, t := 1 } 977 0 0 1),
        ((14, 5), .pdd (127000000000000) { m := 1953, r := 3 / 5, t := 2 } 977 1 2 10),
        ((14, 6), .pdd (1990000000000) { m := 1953, r := 0, t := 1 } 977 0 0 1)
      ]
    },
    {
      lamPrev := 2960300000000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 21 / 2000, 13 / 1000, 9 / 400, 61 / 2000, 21 / 500, 1 / 20, 109 / 2000, 67 / 1000, 139 / 2000, 21 / 250, 21 / 250, 37 / 400, 43 / 400, 5 / 42, 16 / 105, 17 / 84, 2 / 7, 19 / 42],
        ds := [1209 / 10000000, 1189 / 5000000, 3171 / 10000000, 3053 / 5000000, 4071 / 5000000, 1357 / 1250000, 579 / 400000, 193 / 100000, 12867 / 5000000, 34313 / 10000000, 45751 / 10000000, 30501 / 5000000, 10167 / 1250000, 108449 / 10000000, 144599 / 10000000, 90467 / 2500000, 177363 / 2500000, 1626821 / 10000000, 2460071 / 5000000],
        B' := 24008 / 25,
        cert := { m := 1920, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1908, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1908, r := 0, t := 1 }),
        ((4, 12), .pdd (73300) { m := 1939, r := 9 / 10, t := 2 } 970 0 0 1),
        ((4, 13), .pdd (40800) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((4, 14), .pdd (24900) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((4, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1908, r := 0, t := 1 }),
        ((6, 9), .pdd (4790000) { m := 1939, r := 9 / 10, t := 4 } 970 0 0 1),
        ((6, 10), .pdd (1620000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((6, 11), .pdd (684000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((6, 12), .pdd (338000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((6, 13), .pdd (188000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((6, 14), .pdd (115000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((7, 8), .pdd (43900000) { m := 1939, r := 9 / 10, t := 2 } 970 0 0 1),
        ((7, 9), .pdd (10900000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((7, 10), .pdd (3690000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((7, 11), .pdd (1550000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((7, 12), .pdd (769000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((7, 13), .pdd (428000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((10, 6), .pdd (49400000000) { m := 1939, r := 9 / 10, t := 2 } 970 0 0 1),
        ((10, 7), .pdd (3610000000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((10, 8), .pdd (560000000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((10, 9), .pdd (139000000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((10, 10), .pdd (47100000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((11, 6), .pdd (75700000000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((11, 7), .pdd (5530000000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((11, 8), .pdd (858000000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((11, 9), .pdd (213000000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((13, 5), .pdd (23100000000000) { m := 1939, r := 9 / 10, t := 2 } 970 0 0 1),
        ((13, 6), .pdd (452000000000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((13, 7), .pdd (33000000000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((14, 5), .pdd (33200000000000) { m := 1939, r := 0, t := 1 } 970 0 0 1),
        ((14, 6), .pdd (650000000000) { m := 1939, r := 0, t := 1 } 970 0 0 1)
      ]
    },
    {
      lamPrev := 1126400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 11 / 1000, 29 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 67 / 1000, 163 / 2000, 21 / 250, 7 / 80, 43 / 400, 43 / 400, 5 / 42, 16 / 105, 17 / 84, 2 / 7, 19 / 42],
        ds := [1209 / 10000000, 771 / 2500000, 4113 / 10000000, 761 / 1250000, 4059 / 5000000, 1353 / 1250000, 14433 / 10000000, 4811 / 2500000, 25659 / 10000000, 8553 / 2500000, 2851 / 625000, 30411 / 5000000, 10137 / 1250000, 108129 / 10000000, 144173 / 10000000, 90467 / 2500000, 177363 / 2500000, 1626821 / 10000000, 2460071 / 5000000],
        B' := 95547 / 100,
        cert := { m := 1910, r := 47 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1908, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1908, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1908, r := 0, t := 1 }),
        ((3, 14), .pdd (6270) { m := 1920, r := 0, t := 1 } 961 1 6 10),
        ((3, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1908, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1908, r := 0, t := 1 }),
        ((4, 12), .pdd (35800) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((4, 13), .pdd (20900) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((4, 14), .pdd (13300) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((4, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1908, r := 0, t := 1 }),
        ((5, 10), .pdd (298000) { m := 1920, r := 3 / 5, t := 2 } 961 4 17 100),
        ((5, 11), .pdd (135000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((5, 12), .pdd (70500) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((5, 13), .pdd (41200) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((5, 14), .pdd (26100) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((5, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((6, 9), .pdd (1910000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((6, 10), .pdd (707000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((6, 11), .pdd (320000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((6, 12), .pdd (167000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((6, 13), .pdd (97600) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((6, 14), .pdd (62000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((7, 8), .pdd (15500000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((7, 9), .pdd (4300000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((7, 10), .pdd (1590000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((7, 11), .pdd (720000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((7, 12), .pdd (377000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((7, 13), .pdd (220000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((8, 7), .pdd (185000000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((8, 8), .pdd (33300000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((8, 9), .pdd (9240000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((8, 10), .pdd (3420000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((8, 11), .pdd (1540000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((8, 12), .pdd (808000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((10, 6), .pdd (8060000000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((10, 7), .pdd (726000000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((10, 8), .pdd (131000000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((10, 9), .pdd (36300000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((10, 10), .pdd (13400000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((12, 5), .pdd (2050000000000) { m := 1920, r := 3 / 5, t := 2 } 961 8 85 1000),
        ((12, 6), .pdd (54900000000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((12, 7), .pdd (4940000000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((12, 8), .pdd (890000000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((13, 5), .pdd (2430000000000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((13, 6), .pdd (65000000000) { m := 1920, r := 0, t := 1 } 961 0 0 1),
        ((13, 7), .pdd (5850000000) { m := 1920, r := 0, t := 1 } 961 0 0 1)
      ]
    },
    {
      lamPrev := 693630000000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 13 / 1000, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 67 / 1000, 163 / 2000, 21 / 250, 97 / 1000, 43 / 400, 43 / 400, 5 / 42, 16 / 105, 17 / 84, 2 / 7, 19 / 42],
        ds := [1209 / 10000000, 3419 / 10000000, 4559 / 10000000, 6079 / 10000000, 4053 / 5000000, 10809 / 10000000, 3603 / 2500000, 19217 / 10000000, 25623 / 10000000, 8541 / 2500000, 2847 / 625000, 60737 / 10000000, 80983 / 10000000, 53989 / 5000000, 143971 / 10000000, 90467 / 2500000, 177363 / 2500000, 1626821 / 10000000, 2460071 / 5000000],
        B' := 47679 / 50,
        cert := { m := 1907, r := 4 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1908, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1908, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1908, r := 0, t := 1 }),
        ((3, 14), .pdd (4290) { m := 1910, r := 0, t := 1 } 956 1 5 10),
        ((3, 15), .dmax { m := 1908, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1908, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1908, r := 0, t := 1 }),
        ((12, 5), .pdd (605000000000) { m := 1910, r := 47 / 50, t := 4 } 956 16 33 1000),
        ((12, 6), .pdd (18900000000) { m := 1910, r := 0, t := 1 } 956 0 0 1),
        ((12, 7), .pdd (1900000000) { m := 1910, r := 0, t := 1 } 956 0 0 1),
        ((12, 8), .pdd (368000000) { m := 1910, r := 0, t := 1 } 956 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m0_r0_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid0_twenty_W_P none caps_20_w10_1 chain_20_P_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_twenty_W_P_m0
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_twenty_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 20 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_twenty_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_twenty_W_P primes_twenty_W_P
    851 16 55 1000 modulus_twenty_W_P primes_twenty_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_twenty_W_P.toFinset, q) = NQ_twenty_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_twenty_W_P_eq.symm)
  have hdvd : 232792560 * NQ_twenty_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_20_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 20) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_twenty_W_P) (Q := primes_twenty_W_P.toFinset) (facs := facsBase20)
    (tab := GcdShiftGen.dmaxTable 20) (Mn := StagedCells.sharpM_20)
    (B_mid := B_mid0_twenty_W_P) (H0 := 2217) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_20_ok hdvd GcdShiftGen.checkDmaxTable_20_ok sharpM_20_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_20_w10_1 chain_20_P_m0_r0
    rfl (by norm_num [chain_20_P_m0_r0]) rfl (by norm_num [chain_20_P_m0_r0])
    (fun k₀ hmax => h0_shape_twenty_2217 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_20_P_m0_r0, caps_20_w10_1] using rppAllOKWRat_of_checkRatCapsNat caps_20_w10_1_ok j hj1 hjle R hR0
        (by simpa [caps_20_w10_1] using hRle) (by simpa [caps_20_w10_1] using hcap_ne) s hs)
    chain_20_P_m0_r0_ok

def B_mid1_twenty_W_P : ℚ := 909

def chain_20_P_m1_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 135200 / 401,
  Dcell := 169,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21, 5 / 42],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000, 510153 / 25000000],
    B' := 20279 / 20,
    cert := { m := 2027, r := 9 / 10, t := 6 }
  },
  steps := [
    {
      lamPrev := 86975000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 19 / 2000, 7 / 500, 43 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 2 / 25, 2 / 21, 5 / 42],
        ds := [2267 / 100000000, 9831 / 100000000, 23997 / 100000000, 8459 / 20000000, 7959 / 12500000, 84897 / 100000000, 28299 / 25000000, 150929 / 100000000, 201239 / 100000000, 268319 / 100000000, 357759 / 100000000, 119253 / 25000000, 764323 / 100000000, 1068011 / 100000000, 510153 / 25000000],
        B' := 24648 / 25,
        cert := { m := 1971, r := 21 / 25, t := 4 }
      },
      closures := [
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 14), .pdd (3930) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((5, 12), .pdd (17100) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 13), .pdd (12000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 14), .pdd (8910) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((6, 11), .pdd (53700) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 12), .pdd (35000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 13), .pdd (24600) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 14), .pdd (18300) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 10), .pdd (222000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 11), .pdd (130000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 12), .pdd (85000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 13), .pdd (59700) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 9), .pdd (966000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 10), .pdd (494000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 11), .pdd (291000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 12), .pdd (189000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 8), .pdd (4380000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 9), .pdd (1820000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 10), .pdd (933000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 11), .pdd (549000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 8), .pdd (14900000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 9), .pdd (6200000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 10), .pdd (3170000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 7), .pdd (76300000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 8), .pdd (23300000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 9), .pdd (9690000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 7), .pdd (250000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 8), .pdd (76000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((13, 6), .pdd (2020000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((13, 7), .pdd (369000000) { m := 1908, r := 0, t := 1 } 954 0 0 1)
      ]
    },
    {
      lamPrev := 5270500000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 500, 21 / 2000, 37 / 2000, 13 / 500, 37 / 1000, 89 / 2000, 109 / 2000, 11 / 200, 67 / 1000, 17 / 250, 21 / 250, 21 / 250, 2 / 21, 5 / 42],
        ds := [2267 / 100000000, 12131 / 100000000, 29697 / 100000000, 13169 / 25000000, 14047 / 20000000, 93647 / 100000000, 124863 / 100000000, 41621 / 25000000, 221979 / 100000000, 73993 / 25000000, 39463 / 10000000, 263087 / 50000000, 350783 / 50000000, 467711 / 50000000, 510153 / 25000000],
        B' := 97383 / 100,
        cert := { m := 1947, r := 33 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 13), .pdd (7620) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 14), .pdd (5370) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((5, 11), .pdd (45800) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 12), .pdd (27700) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 13), .pdd (18300) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 14), .pdd (12900) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((6, 10), .pdd (162000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 11), .pdd (87400) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 12), .pdd (52900) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 13), .pdd (34900) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 14), .pdd (24600) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 9), .pdd (821000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 10), .pdd (376000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 11), .pdd (203000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 12), .pdd (122000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 13), .pdd (80800) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 8), .pdd (4480000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 9), .pdd (1630000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 10), .pdd (746000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 11), .pdd (402000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 12), .pdd (243000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 7), .pdd (56800000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 8), .pdd (14500000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 9), .pdd (5270000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 10), .pdd (2420000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 11), .pdd (1300000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 7), .pdd (96400000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 8), .pdd (24600000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 9), .pdd (8960000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 10), .pdd (4100000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 6), .pdd (2020000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 7), .pdd (293000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 8), .pdd (74900000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 9), .pdd (27200000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 6), .pdd (2710000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 7), .pdd (392000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 8), .pdd (100000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((13, 6), .pdd (8310000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((13, 7), .pdd (1200000000) { m := 1908, r := 0, t := 1 } 954 0 0 1)
      ]
    },
    {
      lamPrev := 1572700000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 23 / 2000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 133 / 2000, 67 / 1000, 41 / 500, 21 / 250, 21 / 250, 103 / 1000, 5 / 42],
        ds := [2267 / 100000000, 2023 / 10000000, 7599 / 25000000, 27541 / 50000000, 73443 / 100000000, 3917 / 4000000, 130567 / 100000000, 17409 / 10000000, 5803 / 2500000, 154747 / 50000000, 412659 / 100000000, 550213 / 100000000, 366809 / 50000000, 1219821 / 100000000, 406607 / 25000000],
        B' := 96363 / 100,
        cert := { m := 1927, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 15), .pdd (2110) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 13), .pdd (9140) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 14), .pdd (6290) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((5, 11), .pdd (50900) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 12), .pdd (29800) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 13), .pdd (19100) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 14), .pdd (13200) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((9, 7), .pdd (57100000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 8), .pdd (13500000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 9), .pdd (4640000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 10), .pdd (2030000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 11), .pdd (1050000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 6), .pdd (1990000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 7), .pdd (261000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 8), .pdd (61800000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 9), .pdd (21200000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((14, 5), .pdd (421000000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((14, 6), .pdd (19200000000) { m := 1908, r := 0, t := 1 } 954 0 0 1)
      ]
    },
    {
      lamPrev := 567120000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 13 / 1000, 9 / 400, 61 / 2000, 83 / 2000, 101 / 2000, 109 / 2000, 67 / 1000, 71 / 1000, 21 / 250, 21 / 250, 191 / 2000, 43 / 400, 5 / 42],
        ds := [2267 / 100000000, 2023 / 10000000, 9019 / 20000000, 61071 / 100000000, 20357 / 25000000, 108571 / 100000000, 72381 / 50000000, 24127 / 12500000, 51471 / 20000000, 17157 / 5000000, 457521 / 100000000, 610029 / 100000000, 203343 / 25000000, 1084497 / 100000000, 1445997 / 100000000],
        B' := 95171 / 100,
        cert := { m := 1903, r := 21 / 50, t := 4 }
      },
      closures := [
        ((3, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 12), .pdd (16830) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 13), .pdd (10600) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 14), .pdd (7130) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((6, 9), .pdd (662000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 10), .pdd (278000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 11), .pdd (140000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 12), .pdd (79600) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 13), .pdd (49900) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 14), .pdd (33700) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 8), .pdd (4390000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 9), .pdd (1430000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 10), .pdd (602000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 11), .pdd (302000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 12), .pdd (172000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 13), .pdd (108000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 7), .pdd (92900000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 8), .pdd (20700000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 9), .pdd (6740000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 10), .pdd (2830000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 11), .pdd (1420000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 6), .pdd (2000000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 7), .pdd (240000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 8), .pdd (53400000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 9), .pdd (17400000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 10), .pdd (7310000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 6), .pdd (3290000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 7), .pdd (396000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 8), .pdd (88000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 9), .pdd (28700000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((13, 5), .pdd (419000000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((13, 6), .pdd (17000000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((13, 7), .pdd (2040000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((14, 5), .pdd (697000000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((14, 6), .pdd (28300000000) { m := 1908, r := 0, t := 1 } 954 0 0 1)
      ]
    },
    {
      lamPrev := 172310000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 3 / 400, 3 / 200, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 67 / 1000, 163 / 2000, 21 / 250, 91 / 1000, 43 / 400, 43 / 400, 5 / 42],
        ds := [4899 / 100000000, 8799 / 50000000, 45797 / 100000000, 61063 / 100000000, 40709 / 50000000, 54279 / 50000000, 18093 / 12500000, 6031 / 3125000, 257323 / 100000000, 171549 / 50000000, 57183 / 12500000, 609953 / 100000000, 813271 / 100000000, 542181 / 50000000, 180727 / 12500000],
        B' := 47263 / 50,
        cert := { m := 1890, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 14), .pdd (3180) { m := 1903, r := 0, t := 1 } 952 1 29 100),
        ((3, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 12), .pdd (16800) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((4, 13), .pdd (10400) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((4, 14), .pdd (6970) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((5, 10), .pdd (119000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((5, 11), .pdd (58800) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((5, 12), .pdd (33100) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((5, 13), .pdd (20600) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((5, 14), .pdd (13700) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((5, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((6, 9), .pdd (682000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((6, 10), .pdd (282000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((6, 11), .pdd (139000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((6, 12), .pdd (78500) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((6, 13), .pdd (48800) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((6, 14), .pdd (32600) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((7, 8), .pdd (4810000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((7, 9), .pdd (1540000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((7, 10), .pdd (635000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((7, 11), .pdd (314000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((7, 12), .pdd (177000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((7, 13), .pdd (110000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((8, 7), .pdd (47600000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((8, 8), .pdd (10300000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((8, 9), .pdd (3300000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((8, 10), .pdd (1360000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((8, 11), .pdd (674000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((8, 12), .pdd (379000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((10, 6), .pdd (1600000000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((10, 7), .pdd (187000000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((10, 8), .pdd (40500000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((10, 9), .pdd (13000000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((10, 10), .pdd (5350000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((12, 5), .pdd (237000000000) { m := 1903, r := 21 / 50, t := 2 } 952 2 145 1000),
        ((12, 6), .pdd (9250000000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((12, 7), .pdd (1080000000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((12, 8), .pdd (234000000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((13, 5), .pdd (330000000000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((13, 6), .pdd (12900000000) { m := 1903, r := 0, t := 1 } 952 0 0 1),
        ((13, 7), .pdd (1510000000) { m := 1903, r := 0, t := 1 } 952 0 0 1)
      ]
    },
    {
      lamPrev := 90387000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 1 / 125, 33 / 2000, 51 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 21 / 250, 13 / 125, 43 / 400, 43 / 400, 5 / 42],
        ds := [4899 / 100000000, 20697 / 100000000, 45771 / 100000000, 61029 / 100000000, 20343 / 25000000, 108497 / 100000000, 144663 / 100000000, 38577 / 20000000, 257181 / 100000000, 342909 / 100000000, 457213 / 100000000, 304809 / 50000000, 101603 / 12500000, 541883 / 50000000, 722511 / 50000000],
        B' := 94371 / 100,
        cert := { m := 1887, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 14), .pdd (2090) { m := 1890, r := 0, t := 1 } 946 0 0 1),
        ((3, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 11), .pdd (19100) { m := 1890, r := 0, t := 1 } 946 1 7 10),
        ((4, 12), .pdd (11200) { m := 1890, r := 0, t := 1 } 946 0 0 1),
        ((4, 13), .pdd (7150) { m := 1890, r := 0, t := 1 } 946 0 0 1),
        ((4, 14), .pdd (4910) { m := 1890, r := 0, t := 1 } 946 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((9, 6), .pdd (359000000) { m := 1890, r := 0, t := 1 } 946 1 74 100),
        ((9, 7), .pdd (48100000) { m := 1890, r := 0, t := 1 } 946 0 0 1),
        ((9, 8), .pdd (11500000) { m := 1890, r := 0, t := 1 } 946 0 0 1),
        ((9, 9), .pdd (3970000) { m := 1890, r := 0, t := 1 } 946 0 0 1),
        ((9, 10), .pdd (1740000) { m := 1890, r := 0, t := 1 } 946 0 0 1),
        ((9, 11), .pdd (901000) { m := 1890, r := 0, t := 1 } 946 0 0 1),
        ((12, 5), .pdd (47400000000) { m := 1890, r := 1 / 2, t := 2 } 946 8 92 1000),
        ((12, 6), .pdd (2280000000) { m := 1890, r := 0, t := 1 } 946 0 0 1),
        ((12, 7), .pdd (306000000) { m := 1890, r := 0, t := 1 } 946 0 0 1),
        ((12, 8), .pdd (73400000) { m := 1890, r := 0, t := 1 } 946 0 0 1)
      ]
    },
    {
      lamPrev := 77410000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 17 / 2000, 33 / 2000, 27 / 1000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 21 / 250, 421 / 4000, 43 / 400, 43 / 400, 5 / 42],
        ds := [4899 / 100000000, 23997 / 100000000, 2859 / 6250000, 60993 / 100000000, 3253 / 4000000, 54217 / 50000000, 144579 / 100000000, 192773 / 100000000, 257031 / 100000000, 85677 / 25000000, 91389 / 20000000, 609261 / 100000000, 812349 / 100000000, 270783 / 25000000, 1444177 / 100000000],
        B' := 94231 / 100,
        cert := { m := 1884, r := 31 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 11), .pdd (15920) { m := 1887, r := 2 / 5, t := 4 } 944 4 725 10000),
        ((4, 12), .pdd (9400) { m := 1887, r := 0, t := 1 } 944 0 0 1),
        ((4, 13), .pdd (6070) { m := 1887, r := 0, t := 1 } 944 0 0 1),
        ((4, 14), .pdd (4200) { m := 1887, r := 0, t := 1 } 944 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((12, 5), .pdd (35000000000) { m := 1887, r := 0, t := 1 } 944 0 0 1),
        ((12, 6), .pdd (1780000000) { m := 1887, r := 0, t := 1 } 944 0 0 1),
        ((12, 7), .pdd (246000000) { m := 1887, r := 0, t := 1 } 944 0 0 1),
        ((12, 8), .pdd (60400000) { m := 1887, r := 0, t := 1 } 944 0 0 1)
      ]
    },
    {
      lamPrev := 67274000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 9 / 1000, 33 / 2000, 11 / 400, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 17 / 200, 421 / 4000, 43 / 400, 43 / 400, 5 / 42],
        ds := [4899 / 100000000, 27497 / 100000000, 45717 / 100000000, 15239 / 25000000, 3251 / 4000000, 108367 / 100000000, 14449 / 10000000, 96327 / 50000000, 32109 / 12500000, 10703 / 3125000, 228331 / 50000000, 608883 / 100000000, 162369 / 20000000, 54123 / 5000000, 1443281 / 100000000],
        B' := 94103 / 100,
        cert := { m := 1882, r := 3 / 50, t := 2 }
      },
      closures := [
        ((2, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 11), .pdd (14200) { m := 1884, r := 0, t := 1 } 943 1 6 10),
        ((4, 12), .pdd (8430) { m := 1884, r := 0, t := 1 } 943 0 0 1),
        ((4, 13), .pdd (5480) { m := 1884, r := 0, t := 1 } 943 0 0 1),
        ((4, 14), .pdd (3810) { m := 1884, r := 0, t := 1 } 943 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((11, 5), .pdd (22800000000) { m := 1884, r := 3 / 5, t := 2 } 943 4 172 1000),
        ((11, 6), .pdd (1210000000) { m := 1884, r := 0, t := 1 } 943 0 0 1),
        ((11, 7), .pdd (172000000) { m := 1884, r := 0, t := 1 } 943 0 0 1),
        ((11, 8), .pdd (43300000) { m := 1884, r := 0, t := 1 } 943 0 0 1),
        ((11, 9), .pdd (15400000) { m := 1884, r := 0, t := 1 } 943 0 0 1)
      ]
    },
    {
      lamPrev := 59183000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 19 / 2000, 33 / 2000, 57 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 7 / 80, 421 / 4000, 43 / 400, 43 / 400, 5 / 42],
        ds := [4899 / 100000000, 7799 / 25000000, 45687 / 100000000, 15229 / 25000000, 40611 / 50000000, 13537 / 12500000, 28879 / 20000000, 192527 / 100000000, 256703 / 100000000, 342271 / 100000000, 228181 / 50000000, 608483 / 100000000, 811311 / 100000000, 1081749 / 100000000, 1442333 / 100000000],
        B' := 18797 / 20,
        cert := { m := 1879, r := 7 / 10, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 11), .pdd (12400) { m := 1882, r := 0, t := 1 } 942 2 48 100),
        ((4, 12), .pdd (7440) { m := 1882, r := 0, t := 1 } 942 0 0 1),
        ((4, 13), .pdd (4870) { m := 1882, r := 0, t := 1 } 942 0 0 1),
        ((4, 14), .pdd (3400) { m := 1882, r := 0, t := 1 } 942 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((11, 5), .pdd (16500000000) { m := 1882, r := 0, t := 1 } 942 16 6 100),
        ((11, 6), .pdd (914000000) { m := 1882, r := 0, t := 1 } 942 0 0 1),
        ((11, 7), .pdd (134000000) { m := 1882, r := 0, t := 1 } 942 0 0 1),
        ((11, 8), .pdd (34400000) { m := 1882, r := 0, t := 1 } 942 0 0 1),
        ((11, 9), .pdd (12400000) { m := 1882, r := 0, t := 1 } 942 0 0 1)
      ]
    },
    {
      lamPrev := 52613000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 1 / 100, 33 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 9 / 100, 421 / 4000, 43 / 400, 43 / 400, 5 / 42],
        ds := [4899 / 100000000, 6849 / 20000000, 45661 / 100000000, 30441 / 50000000, 81177 / 100000000, 108237 / 100000000, 144317 / 100000000, 192423 / 100000000, 64141 / 25000000, 171043 / 50000000, 91223 / 20000000, 304077 / 50000000, 810873 / 100000000, 270291 / 25000000, 90097 / 6250000],
        B' := 93899 / 100,
        cert := { m := 1877, r := 49 / 50, t := 6 }
      },
      closures := [
        ((2, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 11), .pdd (10900) { m := 1879, r := 7 / 10, t := 2 } 940 1 1 10),
        ((4, 12), .pdd (6610) { m := 1879, r := 0, t := 1 } 940 0 0 1),
        ((4, 13), .pdd (4350) { m := 1879, r := 0, t := 1 } 940 0 0 1),
        ((4, 14), .pdd (3060) { m := 1879, r := 0, t := 1 } 940 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((11, 5), .pdd (12200000000) { m := 1879, r := 7 / 10, t := 2 } 940 1 15 100),
        ((11, 6), .pdd (704000000) { m := 1879, r := 0, t := 1 } 940 0 0 1),
        ((11, 7), .pdd (106000000) { m := 1879, r := 0, t := 1 } 940 0 0 1),
        ((11, 8), .pdd (27600000) { m := 1879, r := 0, t := 1 } 940 0 0 1),
        ((11, 9), .pdd (10100000) { m := 1879, r := 0, t := 1 } 940 0 0 1)
      ]
    },
    {
      lamPrev := 48270000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 1 / 100, 33 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 183 / 2000, 421 / 4000, 43 / 400, 43 / 400, 121 / 1000],
        ds := [4899 / 100000000, 4387 / 12500000, 1887 / 4000000, 62901 / 100000000, 20967 / 25000000, 4473 / 4000000, 1491 / 1000000, 198801 / 100000000, 66267 / 25000000, 14137 / 4000000, 235617 / 50000000, 628313 / 100000000, 837751 / 100000000, 558501 / 50000000, 1489337 / 100000000],
        B' := 1869 / 2,
        cert := { m := 1869, r := 0, t := 1 }
      },
      closures := [
        ((11, 5), .pdd (9990000000) { m := 1877, r := 9 / 10, t := 2 } 939 0 0 1),
        ((11, 6), .pdd (590000000) { m := 1877, r := 0, t := 1 } 939 0 0 1),
        ((11, 7), .pdd (90600000) { m := 1877, r := 0, t := 1 } 939 0 0 1),
        ((11, 8), .pdd (24000000) { m := 1877, r := 0, t := 1 } 939 0 0 1),
        ((11, 9), .pdd (8870000) { m := 1877, r := 0, t := 1 } 939 0 0 1),
        ((15, 4), .pdd (21400000000000) { m := 1877, r := 9 / 10, t := 4 } 939 0 0 1),
        ((15, 5), .pdd (185000000000) { m := 1877, r := 0, t := 1 } 939 0 0 1)
      ]
    },
    {
      lamPrev := 30825000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 21 / 2000, 37 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400, 219 / 2000, 67 / 500],
        ds := [639 / 10000000, 3769 / 10000000, 259 / 500000, 6907 / 10000000, 921 / 1000000, 307 / 250000, 8187 / 5000000, 2729 / 1250000, 2911 / 1000000, 19407 / 5000000, 6469 / 1250000, 69003 / 10000000, 23001 / 2500000, 122673 / 10000000, 119303 / 5000000],
        B' := 45759 / 50,
        cert := { m := 1830, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 13), .pdd (1500) { m := 1869, r := 0, t := 1 } 935 1 5 10),
        ((3, 14), .pdd (1080) { m := 1869, r := 0, t := 1 } 935 0 0 1),
        ((3, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((11, 5), .pdd (4570000000) { m := 1869, r := 0, t := 1 } 935 0 0 1),
        ((11, 6), .pdd (312000000) { m := 1869, r := 0, t := 1 } 935 0 0 1),
        ((11, 7), .pdd (52900000) { m := 1869, r := 0, t := 1 } 935 0 0 1),
        ((11, 8), .pdd (15000000) { m := 1869, r := 0, t := 1 } 935 0 0 1),
        ((11, 9), .pdd (5840000) { m := 1869, r := 0, t := 1 } 935 0 0 1),
        ((14, 4), .pdd (4760000000000) { m := 1869, r := 0, t := 1 } 935 4 125 1000),
        ((14, 5), .pdd (52500000000) { m := 1869, r := 0, t := 1 } 935 0 0 1),
        ((14, 6), .pdd (3590000000) { m := 1869, r := 0, t := 1 } 935 0 0 1),
        ((15, 4), .pdd (4720000000000) { m := 1869, r := 0, t := 1 } 935 8 625 10000),
        ((15, 5), .pdd (52100000000) { m := 1869, r := 0, t := 1 } 935 0 0 1)
      ]
    },
    {
      lamPrev := 4464500000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 21 / 2000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125, 143 / 1000],
        ds := [1209 / 10000000, 3199 / 10000000, 6597 / 10000000, 2199 / 2500000, 11729 / 10000000, 15639 / 10000000, 20853 / 10000000, 5561 / 2000000, 18537 / 5000000, 49433 / 10000000, 65911 / 10000000, 43941 / 5000000, 117177 / 10000000, 156237 / 10000000, 52079 / 2500000],
        B' := 44139 / 50,
        cert := { m := 1765, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 12), .pdd (585) { m := 1830, r := 0, t := 1 } 916 0 0 1),
        ((3, 13), .pdd (435) { m := 1830, r := 0, t := 1 } 916 0 0 1),
        ((3, 14), .pdd (339) { m := 1830, r := 0, t := 1 } 916 0 0 1),
        ((3, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((13, 4), .pdd (17200000000) { m := 1830, r := 0, t := 1 } 916 0 0 1),
        ((13, 5), .pdd (540000000) { m := 1830, r := 0, t := 1 } 916 0 0 1),
        ((13, 6), .pdd (69100000) { m := 1830, r := 0, t := 1 } 916 0 0 1),
        ((13, 7), .pdd (17800000) { m := 1830, r := 0, t := 1 } 916 0 0 1),
        ((14, 4), .pdd (25000000000) { m := 1830, r := 0, t := 1 } 916 0 0 1),
        ((14, 5), .pdd (786000000) { m := 1830, r := 0, t := 1 } 916 0 0 1),
        ((14, 6), .pdd (101000000) { m := 1830, r := 0, t := 1 } 916 0 0 1),
        ((15, 4), .pdd (51100000000) { m := 1830, r := 0, t := 1 } 916 0 0 1),
        ((15, 5), .pdd (1610000000) { m := 1830, r := 0, t := 1 } 916 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m1_i0_r4_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid1_twenty_W_P (some B_mid0_twenty_W_P) caps_20_w10_1 chain_20_P_m1_i0_r4 = true := by
  decide +kernel

def chain_20_P_m1_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 171200000 / 21691,
  Dcell := 3210,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000],
    B' := 100657 / 100,
    cert := { m := 2013, r := 7 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 33712000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 21 / 2000, 2 / 125, 47 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 113 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 9831 / 100000000, 7999 / 25000000, 47389 / 100000000, 31593 / 50000000, 84249 / 100000000, 112333 / 100000000, 74889 / 50000000, 24963 / 12500000, 8321 / 3125000, 35503 / 10000000, 236687 / 50000000, 392643 / 50000000, 130881 / 12500000],
        B' := 48753 / 50,
        cert := { m := 1950, r := 3 / 25, t := 2 }
      },
      closures := [
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 14), .pdd (3920) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((5, 12), .pdd (17200) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 13), .pdd (11900) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 14), .pdd (9170) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((6, 11), .pdd (64200) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 12), .pdd (41200) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 13), .pdd (28600) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 14), .pdd (22000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 10), .pdd (269000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 11), .pdd (156000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 12), .pdd (99900) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 13), .pdd (69300) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 9), .pdd (1200000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 10), .pdd (600000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 11), .pdd (347000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 12), .pdd (223000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 8), .pdd (5590000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 9), .pdd (2270000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 10), .pdd (1130000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 11), .pdd (655000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 7), .pdd (56900000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 8), .pdd (16700000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 9), .pdd (6790000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 10), .pdd (3390000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 7), .pdd (101000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 8), .pdd (29700000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 9), .pdd (12000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 7), .pdd (330000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 8), .pdd (97000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((13, 6), .pdd (2240000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((13, 7), .pdd (391000000) { m := 1908, r := 0, t := 1 } 954 0 0 1)
      ]
    },
    {
      lamPrev := 1443400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 23 / 2000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 127 / 2000, 67 / 1000, 39 / 500, 21 / 250, 21 / 250, 197 / 2000],
        ds := [2267 / 100000000, 2023 / 10000000, 7599 / 25000000, 27541 / 50000000, 73443 / 100000000, 3917 / 4000000, 130567 / 100000000, 17409 / 10000000, 5803 / 2500000, 154747 / 50000000, 412659 / 100000000, 550213 / 100000000, 366809 / 50000000, 529197 / 50000000],
        B' := 95539 / 100,
        cert := { m := 1910, r := 39 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 15), .pdd (2140) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 13), .pdd (8420) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 14), .pdd (6100) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((5, 11), .pdd (46200) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 12), .pdd (27300) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 13), .pdd (17600) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 14), .pdd (12800) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((6, 10), .pdd (223000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 11), .pdd (117000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 12), .pdd (68800) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 13), .pdd (44500) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 14), .pdd (32200) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 9), .pdd (1170000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 10), .pdd (516000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 11), .pdd (270000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 12), .pdd (159000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 13), .pdd (103000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 8), .pdd (6660000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 9), .pdd (2310000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 10), .pdd (1020000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 11), .pdd (536000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 12), .pdd (316000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 7), .pdd (56700000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 8), .pdd (13700000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 9), .pdd (4770000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 10), .pdd (2110000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 11), .pdd (1100000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 7), .pdd (151000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 8), .pdd (36600000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 9), .pdd (12700000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 10), .pdd (5630000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 6), .pdd (2020000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 7), .pdd (271000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 8), .pdd (65600000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 9), .pdd (22800000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 6), .pdd (4590000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 7), .pdd (616000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 8), .pdd (149000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((14, 5), .pdd (423000000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((14, 6), .pdd (20000000000) { m := 1908, r := 0, t := 1 } 954 0 0 1)
      ]
    },
    {
      lamPrev := 201920000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 3 / 400, 27 / 2000, 1 / 40, 67 / 2000, 179 / 4000, 53 / 1000, 3 / 50, 67 / 1000, 79 / 1000, 21 / 250, 21 / 250, 21 / 200, 43 / 400],
        ds := [4899 / 100000000, 8799 / 50000000, 50153 / 100000000, 66871 / 100000000, 44581 / 50000000, 118883 / 100000000, 158511 / 100000000, 211349 / 100000000, 281799 / 100000000, 93933 / 25000000, 31311 / 6250000, 10437 / 1562500, 57 / 6400, 19 / 1600],
        B' := 23088 / 25,
        cert := { m := 1847, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 19), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 14), .pdd (3850) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((3, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 12), .pdd (17500) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 13), .pdd (10800) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 14), .pdd (7550) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((5, 10), .pdd (149000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 11), .pdd (73300) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 12), .pdd (41100) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 13), .pdd (25400) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 14), .pdd (17700) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((6, 9), .pdd (726000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 10), .pdd (297000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 11), .pdd (146000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 12), .pdd (81900) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 13), .pdd (50600) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 14), .pdd (35300) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 8), .pdd (5170000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 9), .pdd (1630000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 10), .pdd (669000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 11), .pdd (329000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 12), .pdd (184000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 13), .pdd (114000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 7), .pdd (56300000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 8), .pdd (12000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 9), .pdd (3800000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 10), .pdd (1560000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 11), .pdd (765000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 12), .pdd (429000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 7), .pdd (128000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 8), .pdd (27400000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 9), .pdd (8650000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 10), .pdd (3550000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 11), .pdd (1740000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 6), .pdd (2000000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 7), .pdd (227000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 8), .pdd (48600000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 9), .pdd (15400000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 10), .pdd (6300000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 6), .pdd (4790000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 7), .pdd (545000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 8), .pdd (117000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 9), .pdd (36800000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((13, 5), .pdd (426000000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((13, 6), .pdd (16100000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((13, 7), .pdd (1830000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((14, 5), .pdd (1090000000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((14, 6), .pdd (41100000000) { m := 1908, r := 0, t := 1 } 954 0 0 1)
      ]
    },
    {
      lamPrev := 8343000000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 223 / 2000, 17 / 125],
        ds := [1209 / 10000000, 3199 / 10000000, 3621 / 5000000, 9657 / 10000000, 12877 / 10000000, 1717 / 1000000, 11447 / 5000000, 15263 / 5000000, 20351 / 5000000, 5427 / 1000000, 1809 / 250000, 603 / 62500, 201 / 15625, 9701 / 400000],
        B' := 43047 / 50,
        cert := { m := 1721, r := 22 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 13), .pdd (709) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((3, 14), .pdd (560) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((3, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 11), .pdd (3570) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((4, 12), .pdd (2390) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((4, 13), .pdd (1710) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((4, 14), .pdd (1350) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((5, 10), .pdd (14600) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((5, 11), .pdd (8880) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((5, 12), .pdd (5930) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((5, 13), .pdd (4250) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((5, 14), .pdd (3360) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((5, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((8, 7), .pdd (2050000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((8, 8), .pdd (695000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((8, 9), .pdd (311000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((8, 10), .pdd (167000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((8, 11), .pdd (102000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((8, 12), .pdd (68000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((9, 6), .pdd (19100000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((9, 7), .pdd (4160000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((9, 8), .pdd (1410000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((9, 9), .pdd (632000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((9, 10), .pdd (339000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((9, 11), .pdd (207000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((10, 6), .pdd (36900000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((10, 7), .pdd (8050000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((10, 8), .pdd (2730000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((10, 9), .pdd (1220000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((10, 10), .pdd (656000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((11, 5), .pdd (675000000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((11, 6), .pdd (67400000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((11, 7), .pdd (14700000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((11, 8), .pdd (4990000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((11, 9), .pdd (2230000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((12, 5), .pdd (1160000000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((12, 6), .pdd (116000000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((12, 7), .pdd (25200000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((12, 8), .pdd (8560000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((13, 4), .pdd (122000000000) { m := 1847, r := 0, t := 1 } 924 4 12 100),
        ((13, 5), .pdd (2520000000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((13, 6), .pdd (252000000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((13, 7), .pdd (54900000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((14, 4), .pdd (130000000000) { m := 1847, r := 0, t := 1 } 924 1 4 10),
        ((14, 5), .pdd (2680000000) { m := 1847, r := 0, t := 1 } 924 0 0 1),
        ((14, 6), .pdd (268000000) { m := 1847, r := 0, t := 1 } 924 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m1_i0_r5_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid1_twenty_W_P (some B_mid0_twenty_W_P) caps_20_w10_1 chain_20_P_m1_i0_r5 = true := by
  decide +kernel

def chain_20_P_m1_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 1951360000 / 10529,
  Dcell := 60980,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000],
    B' := 99417 / 100,
    cert := { m := 1988, r := 17 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 7895400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 21 / 2000, 33 / 2000, 1 / 40, 63 / 2000, 81 / 2000, 91 / 2000, 109 / 2000, 33 / 500, 67 / 1000, 153 / 2000, 21 / 250],
        ds := [2267 / 100000000, 9831 / 100000000, 7999 / 25000000, 55257 / 100000000, 18419 / 25000000, 19647 / 20000000, 130981 / 100000000, 87321 / 50000000, 232857 / 100000000, 310477 / 100000000, 41397 / 10000000, 551961 / 100000000, 735949 / 100000000],
        B' := 18957 / 20,
        cert := { m := 1895, r := 7 / 10, t := 6 }
      },
      closures := [
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 14), .pdd (5360) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((5, 12), .pdd (21700) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 13), .pdd (15500) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 14), .pdd (11700) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((6, 10), .pdd (150000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 11), .pdd (84000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 12), .pdd (54300) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 13), .pdd (38700) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 14), .pdd (29300) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 9), .pdd (652000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 10), .pdd (313000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 11), .pdd (175000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 12), .pdd (113000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 13), .pdd (80600) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 8), .pdd (4420000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 9), .pdd (1700000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 10), .pdd (817000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 11), .pdd (457000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 12), .pdd (295000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 8), .pdd (8890000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 9), .pdd (3420000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 10), .pdd (1640000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 11), .pdd (918000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 7), .pdd (56100000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 8), .pdd (15500000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 9), .pdd (5950000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 10), .pdd (2860000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 7), .pdd (171000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 8), .pdd (47200000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 9), .pdd (18200000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 6), .pdd (2010000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 7), .pdd (321000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 8), .pdd (88400000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((13, 6), .pdd (4160000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((13, 7), .pdd (664000000) { m := 1908, r := 0, t := 1 } 954 0 0 1)
      ]
    },
    {
      lamPrev := 76889000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 17 / 2000, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 67 / 1000, 163 / 2000, 21 / 250, 37 / 400, 43 / 400],
        ds := [4899 / 100000000, 23997 / 100000000, 13499 / 20000000, 44997 / 50000000, 14999 / 12500000, 15999 / 10000000, 213321 / 100000000, 71107 / 25000000, 189619 / 50000000, 505651 / 100000000, 337101 / 50000000, 898937 / 100000000, 29997 / 2500000],
        B' := 87497 / 100,
        cert := { m := 1749, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 19), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 14), .pdd (2480) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((3, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 12), .pdd (12500) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((4, 13), .pdd (8370) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((4, 14), .pdd (6010) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((5, 10), .pdd (79300) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((5, 11), .pdd (40800) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((5, 12), .pdd (24600) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((5, 13), .pdd (16500) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((5, 14), .pdd (11800) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((5, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((6, 9), .pdd (433000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((6, 10), .pdd (188000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((6, 11), .pdd (96700) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((6, 12), .pdd (58200) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((6, 13), .pdd (39200) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((6, 14), .pdd (28100) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((7, 8), .pdd (2870000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((7, 9), .pdd (975000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((7, 10), .pdd (423000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((7, 11), .pdd (218000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((7, 12), .pdd (131000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((7, 13), .pdd (88100) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((8, 7), .pdd (26100000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((8, 8), .pdd (6150000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((8, 9), .pdd (2090000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((8, 10), .pdd (908000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((8, 11), .pdd (467000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((8, 12), .pdd (281000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((9, 7), .pdd (64400000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((9, 8), .pdd (15200000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((9, 9), .pdd (5160000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((9, 10), .pdd (2240000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((9, 11), .pdd (1150000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((10, 6), .pdd (786000000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((10, 7), .pdd (103000000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((10, 8), .pdd (24200000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((10, 9), .pdd (8230000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((10, 10), .pdd (3570000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((11, 6), .pdd (2100000000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((11, 7), .pdd (274000000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((11, 8), .pdd (64700000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((11, 9), .pdd (22000000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((12, 5), .pdd (91600000000) { m := 1895, r := 7 / 10, t := 2 } 948 1 1 10),
        ((12, 6), .pdd (4230000000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((12, 7), .pdd (553000000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((12, 8), .pdd (130000000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((13, 5), .pdd (137000000000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((13, 6), .pdd (6330000000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((13, 7), .pdd (827000000) { m := 1895, r := 0, t := 1 } 948 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m1_i0_r6_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid1_twenty_W_P (some B_mid0_twenty_W_P) caps_20_w10_1 chain_20_P_m1_i0_r6 = true := by
  decide +kernel

def chain_20_P_m1_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 4634468000 / 1061,
  Dcell := 1158617,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000],
    B' := 48863 / 50,
    cert := { m := 1954, r := 13 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1174000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 3 / 250, 41 / 2000, 59 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 29 / 500, 67 / 1000, 143 / 2000, 21 / 250],
        ds := [2267 / 100000000, 2023 / 10000000, 4387 / 12500000, 73687 / 100000000, 393 / 400000, 131001 / 100000000, 43667 / 25000000, 232891 / 100000000, 155261 / 50000000, 41403 / 10000000, 552041 / 100000000, 388711 / 50000000],
        B' := 44787 / 50,
        cert := { m := 1791, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 15), .pdd (2110) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 13), .pdd (8660) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 14), .pdd (6310) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((5, 11), .pdd (44500) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 12), .pdd (28100) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 13), .pdd (19200) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 14), .pdd (14000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((6, 10), .pdd (187000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 11), .pdd (106000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 12), .pdd (66800) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 13), .pdd (45700) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 14), .pdd (33300) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 9), .pdd (932000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 10), .pdd (434000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 11), .pdd (245000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 12), .pdd (155000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 13), .pdd (106000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 8), .pdd (5170000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 9), .pdd (1850000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 10), .pdd (861000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 11), .pdd (487000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 12), .pdd (307000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 7), .pdd (56600000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 8), .pdd (14200000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 9), .pdd (5070000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 10), .pdd (2360000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 11), .pdd (1330000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 7), .pdd (114000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 8), .pdd (28400000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 9), .pdd (10200000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 10), .pdd (4730000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 6), .pdd (2020000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 7), .pdd (284000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 8), .pdd (71200000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 9), .pdd (25500000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 6), .pdd (3280000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 7), .pdd (462000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((12, 8), .pdd (116000000) { m := 1908, r := 0, t := 1 } 954 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m1_i0_r7_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid1_twenty_W_P (some B_mid0_twenty_W_P) caps_20_w10_1 chain_20_P_m1_i0_r7 = true := by
  decide +kernel

def chain_20_P_m1_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 234812928000 / 2273,
  Dcell := 22013712,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000],
    B' := 95621 / 100,
    cert := { m := 1912, r := 21 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 114860000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 3 / 400, 3 / 200, 1 / 40, 13 / 400, 11 / 250, 51 / 1000, 109 / 2000, 67 / 1000, 143 / 2000, 21 / 250],
        ds := [4899 / 100000000, 8799 / 50000000, 67493 / 100000000, 100371 / 100000000, 33457 / 25000000, 89219 / 50000000, 118959 / 50000000, 39653 / 12500000, 211483 / 50000000, 112791 / 20000000, 388711 / 50000000],
        B' := 8409 / 10,
        cert := { m := 1681, r := 4 / 5, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 14), .pdd (3860) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((3, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 12), .pdd (18700) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 13), .pdd (12100) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 14), .pdd (8470) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((5, 10), .pdd (148000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 11), .pdd (77800) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 12), .pdd (46200) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 13), .pdd (30000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 14), .pdd (21000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((6, 9), .pdd (653000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 10), .pdd (290000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 11), .pdd (152000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 12), .pdd (90500) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 13), .pdd (58800) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 14), .pdd (41000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 8), .pdd (4470000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 9), .pdd (1560000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 10), .pdd (692000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 11), .pdd (364000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 12), .pdd (216000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 13), .pdd (140000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 8), .pdd (12400000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 9), .pdd (4320000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 10), .pdd (1920000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 11), .pdd (1010000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 12), .pdd (599000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 7), .pdd (94400000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 8), .pdd (21500000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 9), .pdd (7510000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 10), .pdd (3340000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((9, 11), .pdd (1750000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 6), .pdd (1980000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 7), .pdd (238000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 8), .pdd (54300000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 9), .pdd (18900000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((10, 10), .pdd (8400000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 6), .pdd (3350000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 7), .pdd (402000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 8), .pdd (91800000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((11, 9), .pdd (32000000) { m := 1908, r := 0, t := 1 } 954 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m1_i0_r8_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid1_twenty_W_P (some B_mid0_twenty_W_P) caps_20_w10_1 chain_20_P_m1_i0_r8 = true := by
  decide +kernel

def chain_20_P_m1_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 4780120240000 / 1949,
  Dcell := 418260521,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000],
    B' := 93127 / 100,
    cert := { m := 1862, r := 27 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 7591100000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000],
        ds := [1209 / 10000000, 3199 / 10000000, 9687 / 10000000, 3229 / 2500000, 8611 / 5000000, 22963 / 10000000, 15309 / 5000000, 1633 / 400000, 27217 / 5000000, 72579 / 10000000],
        B' := 19693 / 25,
        cert := { m := 1575, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 13), .pdd (1300) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((3, 14), .pdd (989) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((3, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 11), .pdd (6490) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((4, 12), .pdd (4360) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((4, 13), .pdd (3140) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((4, 14), .pdd (2390) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((5, 10), .pdd (26400) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((5, 11), .pdd (16100) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((5, 12), .pdd (10800) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((5, 13), .pdd (7800) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((5, 14), .pdd (5930) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((5, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((6, 9), .pdd (117000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((6, 10), .pdd (62600) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((6, 11), .pdd (38200) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((6, 12), .pdd (25700) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((6, 13), .pdd (18500) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((6, 14), .pdd (14100) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((7, 8), .pdd (590000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((7, 9), .pdd (262000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((7, 10), .pdd (141000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((7, 11), .pdd (86100) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((7, 12), .pdd (57800) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((7, 13), .pdd (41700) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((8, 7), .pdd (3770000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((8, 8), .pdd (1270000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((8, 9), .pdd (563000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((8, 10), .pdd (302000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((8, 11), .pdd (185000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((8, 12), .pdd (124000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((9, 6), .pdd (36200000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((9, 7), .pdd (7670000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((9, 8), .pdd (2570000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((9, 9), .pdd (1140000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((9, 10), .pdd (614000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((9, 11), .pdd (376000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((10, 6), .pdd (69900000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((10, 7), .pdd (14800000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((10, 8), .pdd (4970000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((10, 9), .pdd (2210000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((10, 10), .pdd (1190000) { m := 1862, r := 0, t := 1 } 932 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m1_i0_r9_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid1_twenty_W_P (some B_mid0_twenty_W_P) caps_20_w10_1 chain_20_P_m1_i0_r9 = true := by
  decide +kernel

def chain_20_P_m1_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 1271511983520000 / 3361,
  Dcell := 7946949897,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000],
    B' := 92131 / 100,
    cert := { m := 1842, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 345270000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800],
        ds := [2249 / 10000000, 6451 / 10000000, 4989 / 5000000, 1663 / 1250000, 17739 / 10000000, 23653 / 10000000, 15769 / 5000000, 42051 / 10000000, 56069 / 10000000],
        B' := 19339 / 25,
        cert := { m := 1547, r := 3 / 25, t := 2 }
      },
      closures := [
        ((1, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 14), .pdd (328) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((2, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 12), .pdd (1660) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((3, 13), .pdd (1190) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((3, 14), .pdd (906) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((3, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 11), .pdd (6470) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((4, 12), .pdd (4350) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((4, 13), .pdd (3140) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((4, 14), .pdd (2380) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((5, 10), .pdd (26200) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((5, 11), .pdd (16100) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((5, 12), .pdd (10800) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((5, 13), .pdd (7800) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((5, 14), .pdd (5920) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((5, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((6, 9), .pdd (115000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((6, 10), .pdd (62200) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((6, 11), .pdd (38200) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((6, 12), .pdd (25700) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((6, 13), .pdd (18500) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((6, 14), .pdd (14000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((7, 8), .pdd (574000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((7, 9), .pdd (259000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((7, 10), .pdd (140000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((7, 11), .pdd (85900) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((7, 12), .pdd (57800) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((7, 13), .pdd (41600) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((8, 7), .pdd (3580000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((8, 8), .pdd (1230000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((8, 9), .pdd (556000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((8, 10), .pdd (301000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((8, 11), .pdd (184000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((8, 12), .pdd (124000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((9, 6), .pdd (32900000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((9, 7), .pdd (7290000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((9, 8), .pdd (2500000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((9, 9), .pdd (1130000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((9, 10), .pdd (611000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((9, 11), .pdd (375000) { m := 1842, r := 0, t := 1 } 922 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m1_i0_r10_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid1_twenty_W_P (some B_mid0_twenty_W_P) caps_20_w10_1 chain_20_P_m1_i0_r10 = true := by
  decide +kernel

def chain_20_P_m1_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 9319220711857520000 / 1137,
  Dcell := 116490258898219,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000],
    B' := 47859 / 50,
    cert := { m := 1914, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 8436600000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000],
        ds := [1209 / 10000000, 3199 / 10000000, 10687 / 10000000, 57 / 40000, 19001 / 10000000, 5067 / 2000000, 1689 / 500000, 563 / 125000],
        B' := 16613 / 20,
        cert := { m := 1661, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 13), .pdd (7710) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((3, 14), .pdd (5100) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((3, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 11), .pdd (54800) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 12), .pdd (30400) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 13), .pdd (18600) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 14), .pdd (12300) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((4, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1818, r := 0, t := 1 }),
        ((5, 10), .pdd (282000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 11), .pdd (136000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 12), .pdd (75500) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 13), .pdd (46200) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 14), .pdd (30600) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((5, 15), .dmax { m := 1818, r := 0, t := 1 }),
        ((6, 9), .pdd (1660000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 10), .pdd (668000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 11), .pdd (323000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 12), .pdd (179000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 13), .pdd (110000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((6, 14), .pdd (72600) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 8), .pdd (12100000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 9), .pdd (3740000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 10), .pdd (1500000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 11), .pdd (728000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 12), .pdd (403000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((7, 13), .pdd (247000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 7), .pdd (126000000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 8), .pdd (26100000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 9), .pdd (8030000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 10), .pdd (3230000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 11), .pdd (1560000) { m := 1908, r := 0, t := 1 } 954 0 0 1),
        ((8, 12), .pdd (865000) { m := 1908, r := 0, t := 1 } 954 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m1_i0_r11_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid1_twenty_W_P (some B_mid0_twenty_W_P) caps_20_w10_1 chain_20_P_m1_i0_r11 = true := by
  decide +kernel

private def Wlo_20_P_m1 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_20_P_m1 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 10

private def capsOf_20_P_m1 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_20_w10_1

private def chainOf_20_P_m1 (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_20_P_m1_i0_r4
  | _, 1 => chain_20_P_m1_i0_r5
  | _, 2 => chain_20_P_m1_i0_r6
  | _, 3 => chain_20_P_m1_i0_r7
  | _, 4 => chain_20_P_m1_i0_r8
  | _, 5 => chain_20_P_m1_i0_r9
  | _, 6 => chain_20_P_m1_i0_r10
  | _, _ => chain_20_P_m1_i0_r11

private def ivList_20_P_m1 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_twenty_W_P_m1
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_twenty_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 20 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_twenty_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_twenty_W_P primes_twenty_W_P
    851 16 55 1000 modulus_twenty_W_P primes_twenty_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_twenty_W_P.toFinset, q) = NQ_twenty_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_twenty_W_P_eq.symm)
  have hdvd : 232792560 * NQ_twenty_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_20_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 20) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_twenty_W_P) (Q := primes_twenty_W_P.toFinset) (facs := facsBase20)
    (tab := GcdShiftGen.dmaxTable 20) (Mn := StagedCells.sharpM_20)
    (B_mid := B_mid1_twenty_W_P) (B_prior := (some B_mid0_twenty_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_20_ok hdvd GcdShiftGen.checkDmaxTable_20_ok sharpM_20_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_twenty_W_P_m0 hprev hprime_divs v hv hprim)
    ivList_20_P_m1 Wlo_20_P_m1 Whi_20_P_m1 capsOf_20_P_m1 (fun _ => Fin 8) chainOf_20_P_m1
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_20_P_m1], by norm_num [Wlo_20_P_m1]; linarith, by norm_num [Whi_20_P_m1]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 20 := by
      have h := LonelyRunner.rieszDelta_twenty_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 20) (r_hi := 11) (by omega) hδ
      scCap20 116490258898219 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap20 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap20 r a ≤ (chainOf_20_P_m1 iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap20 4 a ≤ 169 := scCap20_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 5 a ≤ 3210 := scCap20_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 6 a ≤ 60980 := scCap20_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 7 a ≤ 1158617 := scCap20_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 8 a ≤ 22013712 := scCap20_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 9 a ≤ 418260521 := scCap20_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 10 a ≤ 7946949897 := scCap20_P_rowCap_10 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 11 a ≤ 116490258898219 := scCap20_P_rowCap_11 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_20_P_m1 iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 20) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_20_P_m1 iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_20_P_m1 iv ⟨7, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨7, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_20_P_m1 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_20_P_m1_i0_r4 from rfl]; dsimp only [chain_20_P_m1_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (802) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m1 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_20_P_m1_i0_r5 from rfl]; dsimp only [chain_20_P_m1_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (65073 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m1 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_20_P_m1_i0_r6 from rfl]; dsimp only [chain_20_P_m1_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (10529 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m1 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_20_P_m1_i0_r7 from rfl]; dsimp only [chain_20_P_m1_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2122 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m1 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_20_P_m1_i0_r8 from rfl]; dsimp only [chain_20_P_m1_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (6819 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m1 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_20_P_m1_i0_r9 from rfl]; dsimp only [chain_20_P_m1_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (13643 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m1 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_20_P_m1_i0_r10 from rfl]; dsimp only [chain_20_P_m1_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (3361 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m1 ⟨0, hiv⟩ ⟨7, hck⟩ = chain_20_P_m1_i0_r11 from rfl]; dsimp only [chain_20_P_m1_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (1137 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_20_w10_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_20_P_m1, caps_20_w10_1] using hRle) (by simpa [capsOf_20_P_m1, caps_20_w10_1] using hcap_ne) s hs
      simpa [Whi_20_P_m1] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_20_P_m1_i0_r4_ok
      · exact chain_20_P_m1_i0_r5_ok
      · exact chain_20_P_m1_i0_r6_ok
      · exact chain_20_P_m1_i0_r7_ok
      · exact chain_20_P_m1_i0_r8_ok
      · exact chain_20_P_m1_i0_r9_ok
      · exact chain_20_P_m1_i0_r10_ok
      · exact chain_20_P_m1_i0_r11_ok

def B_mid2_twenty_W_P : ℚ := 901

def chain_20_P_m2_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 135200 / 401,
  Dcell := 169,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21, 5 / 42],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000, 510153 / 25000000],
    B' := 20279 / 20,
    cert := { m := 2027, r := 9 / 10, t := 6 }
  },
  steps := [
    {
      lamPrev := 86975000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 1 / 125, 3 / 200, 23 / 1000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 29 / 500, 67 / 1000, 69 / 1000, 21 / 250, 2 / 21, 5 / 42],
        ds := [2267 / 100000000, 7781 / 100000000, 3887 / 25000000, 25417 / 50000000, 67779 / 100000000, 22593 / 25000000, 120497 / 100000000, 160663 / 100000000, 107109 / 50000000, 457 / 160000, 190417 / 50000000, 507779 / 100000000, 369331 / 50000000, 984883 / 100000000, 510153 / 25000000],
        B' := 98691 / 100,
        cert := { m := 1973, r := 41 / 50, t := 4 }
      },
      closures := [
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 14), .pdd (122) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((5, 12), .pdd (286) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 13), .pdd (277) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 14), .pdd (271) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((6, 11), .pdd (689) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 12), .pdd (660) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 13), .pdd (640) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 14), .pdd (626) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 10), .pdd (1780) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 11), .pdd (1670) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 12), .pdd (1600) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 13), .pdd (1550) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 9), .pdd (4330) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 10), .pdd (3960) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 11), .pdd (3720) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 12), .pdd (3570) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 8), .pdd (9370) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 9), .pdd (8190) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 10), .pdd (7490) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 11), .pdd (7040) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 7), .pdd (31600) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 8), .pdd (25600) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 9), .pdd (22400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 10), .pdd (20500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 7), .pdd (61400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 8), .pdd (49800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 9), .pdd (43500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 6), .pdd (252000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 7), .pdd (177000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 8), .pdd (144000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 6), .pdd (338000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 7), .pdd (238000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    },
    {
      lamPrev := 5819700000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 21 / 2000, 39 / 2000, 7 / 250, 37 / 1000, 89 / 2000, 109 / 2000, 61 / 1000, 67 / 1000, 77 / 1000, 21 / 250, 21 / 250, 1 / 10, 5 / 42],
        ds := [2267 / 100000000, 9831 / 100000000, 7999 / 25000000, 55257 / 100000000, 18419 / 25000000, 19647 / 20000000, 130981 / 100000000, 87321 / 50000000, 232857 / 100000000, 310477 / 100000000, 41397 / 10000000, 551961 / 100000000, 735949 / 100000000, 588741 / 50000000, 1668767 / 100000000],
        B' := 97011 / 100,
        cert := { m := 1940, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 13), .pdd (179) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 14), .pdd (166) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((5, 11), .pdd (500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 12), .pdd (446) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 13), .pdd (407) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 14), .pdd (378) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((6, 10), .pdd (1260) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 11), .pdd (1090) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 12), .pdd (968) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 13), .pdd (883) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 14), .pdd (820) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 9), .pdd (3540) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 10), .pdd (2920) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 11), .pdd (2520) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 12), .pdd (2240) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 13), .pdd (2050) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 8), .pdd (9180) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 9), .pdd (7030) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 10), .pdd (5790) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 11), .pdd (4990) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 12), .pdd (4450) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 7), .pdd (31400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 8), .pdd (21500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 9), .pdd (16400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 10), .pdd (13500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 11), .pdd (11700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 7), .pdd (73800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 8), .pdd (50500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 9), .pdd (38700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 10), .pdd (31800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 6), .pdd (247000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 7), .pdd (139000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 8), .pdd (95100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 9), .pdd (72800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 6), .pdd (534000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 7), .pdd (300000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 8), .pdd (205000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((14, 5), .pdd (5560000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((14, 6), .pdd (2160000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    },
    {
      lamPrev := 1084500000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 13 / 1000, 21 / 1000, 61 / 2000, 41 / 1000, 101 / 2000, 109 / 2000, 67 / 1000, 37 / 500, 21 / 250, 21 / 250, 41 / 400, 43 / 400, 5 / 42],
        ds := [2267 / 100000000, 2023 / 10000000, 9019 / 20000000, 61071 / 100000000, 20357 / 25000000, 108571 / 100000000, 72381 / 50000000, 24127 / 12500000, 51471 / 20000000, 17157 / 5000000, 457521 / 100000000, 610029 / 100000000, 203343 / 25000000, 1084497 / 100000000, 1445997 / 100000000],
        B' := 95171 / 100,
        cert := { m := 1903, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 15), .pdd (877 / 10) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 12), .pdd (289) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 13), .pdd (254) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 14), .pdd (228) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((5, 11), .pdd (735) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 12), .pdd (626) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 13), .pdd (550) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 14), .pdd (495) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((6, 9), .pdd (2370) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 10), .pdd (1830) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 11), .pdd (1490) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 12), .pdd (1270) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 13), .pdd (1120) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 14), .pdd (1010) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 8), .pdd (7080) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 9), .pdd (5000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 10), .pdd (3850) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 11), .pdd (3150) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 12), .pdd (2680) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 13), .pdd (2360) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 7), .pdd (54100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 8), .pdd (33300) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 9), .pdd (23500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 10), .pdd (18100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 11), .pdd (14800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 6), .pdd (247000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 7), .pdd (121000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 8), .pdd (74400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 9), .pdd (52500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 10), .pdd (40500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 6), .pdd (471000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 7), .pdd (230000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 8), .pdd (142000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 9), .pdd (100000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 5), .pdd (5510000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 6), .pdd (1760000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 7), .pdd (862000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((14, 5), .pdd (12600000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((14, 6), .pdd (4040000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    },
    {
      lamPrev := 172310000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 400, 3 / 400, 2 / 125, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 21 / 250, 421 / 4000, 43 / 400, 43 / 400, 5 / 42],
        ds := [2499 / 100000000, 9999 / 50000000, 45797 / 100000000, 61063 / 100000000, 40709 / 50000000, 54279 / 50000000, 18093 / 12500000, 6031 / 3125000, 257323 / 100000000, 171549 / 50000000, 57183 / 12500000, 609953 / 100000000, 813271 / 100000000, 542181 / 50000000, 180727 / 12500000],
        B' := 95071 / 100,
        cert := { m := 1901, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 14), .pdd (121) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 15), .pdd (108) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 12), .pdd (387) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 13), .pdd (327) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 14), .pdd (283) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((5, 10), .pdd (1220) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 11), .pdd (941) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 12), .pdd (764) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 13), .pdd (644) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 14), .pdd (559) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((6, 9), .pdd (4030) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 10), .pdd (2890) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 11), .pdd (2230) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 12), .pdd (1810) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 13), .pdd (1530) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 14), .pdd (1330) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 8), .pdd (14100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 9), .pdd (9080) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 10), .pdd (6510) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 11), .pdd (5020) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 12), .pdd (4080) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 13), .pdd (3440) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 7), .pdd (55000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 8), .pdd (30200) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 9), .pdd (19500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 10), .pdd (14000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 11), .pdd (10800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 12), .pdd (8750) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 6), .pdd (266000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 7), .pdd (112000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 8), .pdd (61400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 9), .pdd (39600) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 10), .pdd (28400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 11), .pdd (21900) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 6), .pdd (515000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 7), .pdd (216000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 8), .pdd (119000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 9), .pdd (76600) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 10), .pdd (54900) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 5), .pdd (6260000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 6), .pdd (1610000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 7), .pdd (677000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 8), .pdd (372000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 5), .pdd (16100000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 6), .pdd (4150000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 7), .pdd (1740000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    },
    {
      lamPrev := 155930000000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 3 / 400, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 17 / 200, 421 / 4000, 43 / 400, 43 / 400, 5 / 42],
        ds := [3599 / 100000000, 9449 / 50000000, 45797 / 100000000, 61063 / 100000000, 40709 / 50000000, 54279 / 50000000, 18093 / 12500000, 6031 / 3125000, 257323 / 100000000, 171549 / 50000000, 57183 / 12500000, 609953 / 100000000, 813271 / 100000000, 542181 / 50000000, 180727 / 12500000],
        B' := 94763 / 100,
        cert := { m := 1895, r := 13 / 50, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 14), .pdd (120) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 15), .pdd (107) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((11, 5), .pdd (5470000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 6), .pdd (1390000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 7), .pdd (580000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 8), .pdd (317000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 9), .pdd (203000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    },
    {
      lamPrev := 114580000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 3 / 400, 33 / 2000, 53 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 9 / 100, 421 / 4000, 43 / 400, 43 / 400, 31 / 250],
        ds := [4899 / 100000000, 8799 / 50000000, 24851 / 50000000, 6627 / 10000000, 2209 / 2500000, 58907 / 50000000, 78543 / 50000000, 26181 / 12500000, 55853 / 20000000, 186177 / 50000000, 62059 / 12500000, 661963 / 100000000, 441309 / 50000000, 147103 / 12500000, 1569099 / 100000000],
        B' := 46731 / 50,
        cert := { m := 1869, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 11), .pdd (501) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 12), .pdd (402) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 13), .pdd (336) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 14), .pdd (289) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((11, 5), .pdd (5450000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 6), .pdd (1340000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 7), .pdd (543000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 8), .pdd (291000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 9), .pdd (184000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((15, 4), .pdd (963000000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((15, 5), .pdd (83200000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    },
    {
      lamPrev := 31198000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 9 / 1000, 39 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400, 51 / 400, 143 / 1000],
        ds := [4899 / 100000000, 27497 / 100000000, 413 / 625000, 88107 / 100000000, 117477 / 100000000, 156637 / 100000000, 4177 / 2000000, 278467 / 100000000, 37129 / 10000000, 247527 / 50000000, 82509 / 12500000, 27503 / 3125000, 586731 / 50000000, 1564617 / 100000000, 2086157 / 100000000],
        B' := 89313 / 100,
        cert := { m := 1786, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 13), .pdd (179) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 14), .pdd (151) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 11), .pdd (652) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 12), .pdd (506) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 13), .pdd (410) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 14), .pdd (345) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((11, 5), .pdd (12100000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 6), .pdd (2550000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 7), .pdd (927000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 8), .pdd (457000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 9), .pdd (272000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((14, 4), .pdd (956000000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((14, 5), .pdd (65700000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((14, 6), .pdd (13900000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((15, 4), .pdd (1420000000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((15, 5), .pdd (97800000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m2_i0_r4_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid2_twenty_W_P (some B_mid1_twenty_W_P) caps_20_w10_1 chain_20_P_m2_i0_r4 = true := by
  decide +kernel

def chain_20_P_m2_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 171200000 / 21691,
  Dcell := 3210,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000],
    B' := 100657 / 100,
    cert := { m := 2013, r := 7 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 33712000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 19 / 2000, 33 / 2000, 1 / 40, 61 / 2000, 3 / 80, 89 / 2000, 109 / 2000, 63 / 1000, 67 / 1000, 3 / 40, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 9831 / 100000000, 23997 / 100000000, 52793 / 100000000, 70391 / 100000000, 18771 / 20000000, 125141 / 100000000, 33371 / 20000000, 111237 / 50000000, 296633 / 100000000, 395511 / 100000000, 527349 / 100000000, 175783 / 25000000, 93751 / 10000000],
        B' := 97043 / 100,
        cert := { m := 1940, r := 43 / 50, t := 4 }
      },
      closures := [
        ((2, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 14), .pdd (129) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((5, 12), .pdd (290) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 13), .pdd (278) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 14), .pdd (282) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((6, 11), .pdd (822) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 12), .pdd (776) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 13), .pdd (743) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 14), .pdd (752) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 9), .pdd (2340) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 10), .pdd (2090) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 11), .pdd (1930) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 12), .pdd (1820) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 13), .pdd (1740) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 9), .pdd (5380) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 10), .pdd (4810) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 11), .pdd (4450) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 12), .pdd (4190) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 8), .pdd (12000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 9), .pdd (10200) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 10), .pdd (9090) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 11), .pdd (8400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 7), .pdd (31300) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 8), .pdd (24500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 9), .pdd (20800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 10), .pdd (18600) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 7), .pdd (81100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 8), .pdd (63500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 9), .pdd (54000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 6), .pdd (245000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 7), .pdd (165000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 8), .pdd (129000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 6), .pdd (467000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 7), .pdd (314000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    },
    {
      lamPrev := 908330000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 13 / 1000, 41 / 2000, 61 / 2000, 79 / 2000, 97 / 2000, 109 / 2000, 67 / 1000, 143 / 2000, 21 / 250, 21 / 250, 199 / 2000, 43 / 400],
        ds := [2267 / 100000000, 2023 / 10000000, 9019 / 20000000, 13389 / 20000000, 89261 / 100000000, 23803 / 20000000, 158687 / 100000000, 211583 / 100000000, 282111 / 100000000, 376149 / 100000000, 501533 / 100000000, 668711 / 100000000, 178323 / 20000000, 1188821 / 100000000],
        B' := 46539 / 50,
        cert := { m := 1861, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 15), .pdd (907 / 10) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 13), .pdd (248) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 14), .pdd (234) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((5, 11), .pdd (686) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 12), .pdd (588) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 13), .pdd (520) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 14), .pdd (491) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((6, 9), .pdd (2360) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 10), .pdd (1830) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 11), .pdd (1510) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 12), .pdd (1290) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 13), .pdd (1140) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 14), .pdd (1080) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 8), .pdd (7120) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 9), .pdd (5080) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 10), .pdd (3950) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 11), .pdd (3250) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 12), .pdd (2780) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 13), .pdd (2460) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 8), .pdd (17400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 9), .pdd (12400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 10), .pdd (9670) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 11), .pdd (7960) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 12), .pdd (6820) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 7), .pdd (48600) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 8), .pdd (30300) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 9), .pdd (21600) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 10), .pdd (16800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 11), .pdd (13800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 6), .pdd (246000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 7), .pdd (122000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 8), .pdd (76400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 9), .pdd (54500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 10), .pdd (42300) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 6), .pdd (415000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 7), .pdd (207000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 8), .pdd (129000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 9), .pdd (92100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 6), .pdd (1250000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 7), .pdd (625000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 8), .pdd (390000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 5), .pdd (5433000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 6), .pdd (1780000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 7), .pdd (887000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((14, 5), .pdd (10900000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((14, 6), .pdd (3570000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    },
    {
      lamPrev := 17232000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400, 33 / 250],
        ds := [4899 / 100000000, 9799 / 25000000, 6729 / 10000000, 89721 / 100000000, 119629 / 100000000, 79753 / 50000000, 8507 / 4000000, 283567 / 100000000, 37809 / 10000000, 12603 / 2500000, 672161 / 100000000, 179243 / 20000000, 597477 / 50000000, 469373 / 20000000],
        B' := 87637 / 100,
        cert := { m := 1752, r := 37 / 50, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 13), .pdd (180) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 14), .pdd (157) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 11), .pdd (695) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 12), .pdd (536) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 13), .pdd (433) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 14), .pdd (379) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((5, 10), .pdd (2380) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 11), .pdd (1730) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 12), .pdd (1330) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 13), .pdd (1080) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 14), .pdd (943) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((6, 9), .pdd (8480) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 10), .pdd (5650) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 11), .pdd (4100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 12), .pdd (3160) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 13), .pdd (2560) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 14), .pdd (2240) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 8), .pdd (32400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 9), .pdd (19100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 10), .pdd (12700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 11), .pdd (9230) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 12), .pdd (7120) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 13), .pdd (5750) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 7), .pdd (143000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 8), .pdd (69600) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 9), .pdd (41000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 10), .pdd (27300) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 11), .pdd (19800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 12), .pdd (15300) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 6), .pdd (812000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 7), .pdd (291000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 8), .pdd (142000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 9), .pdd (83300) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 10), .pdd (55500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 11), .pdd (40300) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 6), .pdd (1570000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 7), .pdd (562000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 8), .pdd (274000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 9), .pdd (161000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 10), .pdd (107000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 5), .pdd (13900000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 6), .pdd (2870000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 7), .pdd (1030000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 8), .pdd (500000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 9), .pdd (294000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 5), .pdd (23800000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 6), .pdd (4920000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 7), .pdd (1760000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 8), .pdd (857000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 5), .pdd (61300000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 6), .pdd (12600000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 7), .pdd (4530000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((14, 4), .pdd (963000000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((14, 5), .pdd (63900000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((14, 6), .pdd (13200000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m2_i0_r5_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid2_twenty_W_P (some B_mid1_twenty_W_P) caps_20_w10_1 chain_20_P_m2_i0_r5 = true := by
  decide +kernel

def chain_20_P_m2_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 1951360000 / 10529,
  Dcell := 60980,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000],
    B' := 99417 / 100,
    cert := { m := 1988, r := 17 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 7895400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 21 / 2000, 17 / 1000, 1 / 40, 69 / 2000, 11 / 250, 101 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 21 / 250],
        ds := [2267 / 100000000, 9831 / 100000000, 7999 / 25000000, 55257 / 100000000, 18419 / 25000000, 19647 / 20000000, 130981 / 100000000, 87321 / 50000000, 232857 / 100000000, 310477 / 100000000, 41397 / 10000000, 551961 / 100000000, 735949 / 100000000],
        B' := 18957 / 20,
        cert := { m := 1895, r := 7 / 10, t := 6 }
      },
      closures := [
        ((2, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 13), .pdd (177) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 14), .pdd (176) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((5, 12), .pdd (410) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 13), .pdd (404) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 14), .pdd (401) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((6, 10), .pdd (996) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 11), .pdd (890) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 12), .pdd (845) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 13), .pdd (833) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 14), .pdd (827) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 9), .pdd (2390) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 10), .pdd (2050) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 11), .pdd (1830) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 12), .pdd (1740) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 13), .pdd (1710) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 8), .pdd (7060) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 9), .pdd (5700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 10), .pdd (4900) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 11), .pdd (4370) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 12), .pdd (4150) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 8), .pdd (19000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 9), .pdd (15400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 10), .pdd (13200) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 11), .pdd (11800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 7), .pdd (42800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 8), .pdd (31400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 9), .pdd (25300) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 10), .pdd (21700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 7), .pdd (138000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 8), .pdd (101000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 9), .pdd (81500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 6), .pdd (283000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 7), .pdd (174000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 8), .pdd (128000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 6), .pdd (867000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 7), .pdd (534000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    },
    {
      lamPrev := 76889000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 3 / 400, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 21 / 250, 421 / 4000, 43 / 400],
        ds := [4899 / 100000000, 8799 / 50000000, 8451 / 12500000, 2817 / 3125000, 120193 / 100000000, 80129 / 50000000, 106839 / 50000000, 56981 / 20000000, 189937 / 50000000, 506499 / 100000000, 675333 / 100000000, 225111 / 25000000, 75037 / 6250000],
        B' := 8779 / 10,
        cert := { m := 1755, r := 4 / 5, t := 6 }
      },
      closures := [
        ((1, 19), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 14), .pdd (135) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 12), .pdd (404) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 13), .pdd (359) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 14), .pdd (326) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((5, 10), .pdd (1230) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 11), .pdd (948) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 12), .pdd (796) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 13), .pdd (707) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 14), .pdd (643) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((6, 9), .pdd (4070) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 10), .pdd (2920) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 11), .pdd (2250) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 12), .pdd (1890) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 13), .pdd (1680) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 14), .pdd (1530) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 8), .pdd (14200) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 9), .pdd (9160) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 10), .pdd (6570) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 11), .pdd (5060) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 12), .pdd (4250) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 13), .pdd (3780) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 7), .pdd (55700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 8), .pdd (30500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 9), .pdd (19700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 10), .pdd (14100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 11), .pdd (10900) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 12), .pdd (9120) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 6), .pdd (270000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 7), .pdd (113000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 8), .pdd (62000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 9), .pdd (40000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 10), .pdd (28700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 11), .pdd (22100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 6), .pdd (522000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 7), .pdd (219000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 8), .pdd (120000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 9), .pdd (77300) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 10), .pdd (55400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 6), .pdd (1400000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 7), .pdd (585000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 8), .pdd (321000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 9), .pdd (207000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 5), .pdd (6360000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 6), .pdd (1640000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 7), .pdd (685000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 8), .pdd (375000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 5), .pdd (16400000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 6), .pdd (4210000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((13, 7), .pdd (1760000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m2_i0_r6_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid2_twenty_W_P (some B_mid1_twenty_W_P) caps_20_w10_1 chain_20_P_m2_i0_r6 = true := by
  decide +kernel

def chain_20_P_m2_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 4634468000 / 1061,
  Dcell := 1158617,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000],
    B' := 48863 / 50,
    cert := { m := 1954, r := 13 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1174000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 7 / 1000, 13 / 1000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 131 / 2000, 67 / 1000, 41 / 500, 21 / 250],
        ds := [2267 / 100000000, 1733 / 10000000, 9599 / 20000000, 9317 / 12500000, 49691 / 50000000, 13251 / 10000000, 176681 / 100000000, 9423 / 4000000, 3141 / 1000000, 1047 / 250000, 349 / 62500, 372267 / 50000000],
        B' := 89367 / 100,
        cert := { m := 1787, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 15), .pdd (841 / 10) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 13), .pdd (225) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 14), .pdd (216) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((5, 11), .pdd (538) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 12), .pdd (499) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 13), .pdd (472) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 14), .pdd (452) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((6, 10), .pdd (1500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 11), .pdd (1360) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 12), .pdd (1260) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 13), .pdd (1190) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 14), .pdd (1140) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 9), .pdd (4180) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 10), .pdd (3480) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 11), .pdd (3140) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 12), .pdd (2920) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 13), .pdd (2760) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 8), .pdd (11100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 9), .pdd (8300) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 10), .pdd (6910) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 11), .pdd (6240) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 12), .pdd (5790) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 7), .pdd (31000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 8), .pdd (20700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 9), .pdd (15500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 10), .pdd (12900) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 11), .pdd (11700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 7), .pdd (91400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 8), .pdd (60800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 9), .pdd (45700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 10), .pdd (38000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 6), .pdd (249000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 7), .pdd (135000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 8), .pdd (89900) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 9), .pdd (67500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 6), .pdd (684000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 7), .pdd (372000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((12, 8), .pdd (248000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m2_i0_r7_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid2_twenty_W_P (some B_mid1_twenty_W_P) caps_20_w10_1 chain_20_P_m2_i0_r7 = true := by
  decide +kernel

def chain_20_P_m2_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 234812928000 / 2273,
  Dcell := 22013712,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000],
    B' := 95621 / 100,
    cert := { m := 1912, r := 21 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 114860000000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 3 / 400, 33 / 2000, 1 / 40, 9 / 250, 179 / 4000, 53 / 1000, 123 / 2000, 67 / 1000, 163 / 2000, 21 / 250],
        ds := [3599 / 100000000, 9449 / 50000000, 18939 / 25000000, 101009 / 100000000, 134679 / 100000000, 179573 / 100000000, 239431 / 100000000, 159621 / 50000000, 53207 / 12500000, 283771 / 50000000, 756723 / 100000000],
        B' := 42097 / 50,
        cert := { m := 1683, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 19), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 14), .pdd (120) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 15), .pdd (112) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 12), .pdd (352) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 13), .pdd (316) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 14), .pdd (290) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((5, 10), .pdd (994) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 11), .pdd (834) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 12), .pdd (728) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 13), .pdd (654) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 14), .pdd (600) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((6, 9), .pdd (2830) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 10), .pdd (2250) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 11), .pdd (1890) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 12), .pdd (1650) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 13), .pdd (1480) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 14), .pdd (1360) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 8), .pdd (8700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 9), .pdd (6370) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 10), .pdd (5060) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 11), .pdd (4250) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 12), .pdd (3710) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 13), .pdd (3330) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 7), .pdd (31100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 8), .pdd (18900) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 9), .pdd (13800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 10), .pdd (11000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 11), .pdd (9220) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 12), .pdd (8040) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 7), .pdd (76000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 8), .pdd (46100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 9), .pdd (33700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 10), .pdd (26800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 11), .pdd (22500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 6), .pdd (262000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 7), .pdd (121000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 8), .pdd (73400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 9), .pdd (53700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 10), .pdd (42700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 6), .pdd (700000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 7), .pdd (324000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 8), .pdd (196000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((11, 9), .pdd (144000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m2_i0_r8_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid2_twenty_W_P (some B_mid1_twenty_W_P) caps_20_w10_1 chain_20_P_m2_i0_r8 = true := by
  decide +kernel

def chain_20_P_m2_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 4780120240000 / 1949,
  Dcell := 418260521,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000],
    B' := 93127 / 100,
    cert := { m := 1862, r := 27 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 7591100000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000],
        ds := [999 / 10000000, 3409 / 10000000, 9687 / 10000000, 3229 / 2500000, 8611 / 5000000, 22963 / 10000000, 15309 / 5000000, 1633 / 400000, 27217 / 5000000, 72579 / 10000000],
        B' := 78899 / 100,
        cert := { m := 1577, r := 49 / 50, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 13), .pdd (214) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 14), .pdd (186) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 11), .pdd (751) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 12), .pdd (610) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 13), .pdd (516) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 14), .pdd (450) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((5, 10), .pdd (2420) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 11), .pdd (1870) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 12), .pdd (1520) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 13), .pdd (1280) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 14), .pdd (1120) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((6, 9), .pdd (8030) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 10), .pdd (5750) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 11), .pdd (4430) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 12), .pdd (3600) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 13), .pdd (3040) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 14), .pdd (2650) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 8), .pdd (28100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 9), .pdd (18100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 10), .pdd (12900) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 11), .pdd (9970) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 12), .pdd (8100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 13), .pdd (6850) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 7), .pdd (111000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 8), .pdd (60400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 9), .pdd (38800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 10), .pdd (27800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 11), .pdd (21400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 12), .pdd (17400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 6), .pdd (545000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 7), .pdd (226000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 8), .pdd (123000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 9), .pdd (78900) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 10), .pdd (56400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 11), .pdd (43500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 6), .pdd (1050000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 7), .pdd (436000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 8), .pdd (237000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 9), .pdd (152000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((10, 10), .pdd (109000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m2_i0_r9_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid2_twenty_W_P (some B_mid1_twenty_W_P) caps_20_w10_1 chain_20_P_m2_i0_r9 = true := by
  decide +kernel

def chain_20_P_m2_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 1271511983520000 / 3361,
  Dcell := 7946949897,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000],
    B' := 92131 / 100,
    cert := { m := 1842, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 345270000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800],
        ds := [2249 / 10000000, 6451 / 10000000, 4989 / 5000000, 1663 / 1250000, 17739 / 10000000, 23653 / 10000000, 15769 / 5000000, 42051 / 10000000, 56069 / 10000000],
        B' := 19339 / 25,
        cert := { m := 1547, r := 3 / 25, t := 2 }
      },
      closures := [
        ((1, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 14), .pdd (133) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((2, 15), .pdd (112) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((2, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 12), .pdd (565) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 13), .pdd (446) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 14), .pdd (366) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 11), .pdd (1980) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 12), .pdd (1490) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 13), .pdd (1170) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 14), .pdd (962) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((5, 10), .pdd (7050) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 11), .pdd (4930) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 12), .pdd (3690) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 13), .pdd (2910) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 14), .pdd (2390) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((6, 9), .pdd (26300) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 10), .pdd (16700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 11), .pdd (11700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 12), .pdd (8760) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 13), .pdd (6910) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 14), .pdd (5670) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 8), .pdd (107000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 9), .pdd (59300) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 10), .pdd (37700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 11), .pdd (26300) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 12), .pdd (19700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 13), .pdd (15600) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 7), .pdd (512000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 8), .pdd (230000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 9), .pdd (127000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 10), .pdd (80800) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 11), .pdd (56500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 12), .pdd (42300) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 6), .pdd (3240000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 7), .pdd (1040000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 8), .pdd (467000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 9), .pdd (259000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 10), .pdd (164000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((9, 11), .pdd (115000) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m2_i0_r10_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid2_twenty_W_P (some B_mid1_twenty_W_P) caps_20_w10_1 chain_20_P_m2_i0_r10 = true := by
  decide +kernel

def chain_20_P_m2_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 9319220711857520000 / 1137,
  Dcell := 116490258898219,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000],
    B' := 47859 / 50,
    cert := { m := 1914, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 8436600000000000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000],
        ds := [809 / 10000000, 3599 / 10000000, 10687 / 10000000, 57 / 40000, 19001 / 10000000, 5067 / 2000000, 1689 / 500000, 563 / 125000],
        B' := 83349 / 100,
        cert := { m := 1666, r := 49 / 50, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 13), .pdd (204) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 14), .pdd (178) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((3, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 11), .pdd (710) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 12), .pdd (580) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 13), .pdd (492) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 14), .pdd (430) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((4, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1802, r := 0, t := 1 }),
        ((5, 10), .pdd (2280) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 11), .pdd (1770) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 12), .pdd (1440) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 13), .pdd (1220) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 14), .pdd (1070) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((5, 15), .dmax { m := 1802, r := 0, t := 1 }),
        ((6, 9), .pdd (7500) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 10), .pdd (5400) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 11), .pdd (4190) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 12), .pdd (3420) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 13), .pdd (2900) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((6, 14), .pdd (2540) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 8), .pdd (26100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 9), .pdd (16900) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 10), .pdd (12200) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 11), .pdd (9430) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 12), .pdd (7700) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((7, 13), .pdd (6530) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 7), .pdd (102000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 8), .pdd (56000) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 9), .pdd (36200) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 10), .pdd (26100) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 11), .pdd (20200) { m := 1818, r := 0, t := 1 } 909 0 0 1),
        ((8, 12), .pdd (16500) { m := 1818, r := 0, t := 1 } 909 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m2_i0_r11_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid2_twenty_W_P (some B_mid1_twenty_W_P) caps_20_w10_1 chain_20_P_m2_i0_r11 = true := by
  decide +kernel

private def Wlo_20_P_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_20_P_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 10

private def capsOf_20_P_m2 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_20_w10_1

private def chainOf_20_P_m2 (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_20_P_m2_i0_r4
  | _, 1 => chain_20_P_m2_i0_r5
  | _, 2 => chain_20_P_m2_i0_r6
  | _, 3 => chain_20_P_m2_i0_r7
  | _, 4 => chain_20_P_m2_i0_r8
  | _, 5 => chain_20_P_m2_i0_r9
  | _, 6 => chain_20_P_m2_i0_r10
  | _, _ => chain_20_P_m2_i0_r11

private def ivList_20_P_m2 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_twenty_W_P_m2
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_twenty_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 20 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_twenty_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_twenty_W_P primes_twenty_W_P
    851 16 55 1000 modulus_twenty_W_P primes_twenty_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_twenty_W_P.toFinset, q) = NQ_twenty_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_twenty_W_P_eq.symm)
  have hdvd : 232792560 * NQ_twenty_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_20_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 20) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_twenty_W_P) (Q := primes_twenty_W_P.toFinset) (facs := facsBase20)
    (tab := GcdShiftGen.dmaxTable 20) (Mn := StagedCells.sharpM_20)
    (B_mid := B_mid2_twenty_W_P) (B_prior := (some B_mid1_twenty_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_20_ok hdvd GcdShiftGen.checkDmaxTable_20_ok sharpM_20_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_twenty_W_P_m1 hprev hprime_divs v hv hprim)
    ivList_20_P_m2 Wlo_20_P_m2 Whi_20_P_m2 capsOf_20_P_m2 (fun _ => Fin 8) chainOf_20_P_m2
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_20_P_m2], by norm_num [Wlo_20_P_m2]; linarith, by norm_num [Whi_20_P_m2]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 20 := by
      have h := LonelyRunner.rieszDelta_twenty_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 20) (r_hi := 11) (by omega) hδ
      scCap20 116490258898219 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap20 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap20 r a ≤ (chainOf_20_P_m2 iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap20 4 a ≤ 169 := scCap20_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 5 a ≤ 3210 := scCap20_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 6 a ≤ 60980 := scCap20_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 7 a ≤ 1158617 := scCap20_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 8 a ≤ 22013712 := scCap20_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 9 a ≤ 418260521 := scCap20_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 10 a ≤ 7946949897 := scCap20_P_rowCap_10 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 11 a ≤ 116490258898219 := scCap20_P_rowCap_11 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_20_P_m2 iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 20) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_20_P_m2 iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_20_P_m2 iv ⟨7, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨7, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_20_P_m2 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_20_P_m2_i0_r4 from rfl]; dsimp only [chain_20_P_m2_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (802) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m2 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_20_P_m2_i0_r5 from rfl]; dsimp only [chain_20_P_m2_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (65073 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m2 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_20_P_m2_i0_r6 from rfl]; dsimp only [chain_20_P_m2_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (10529 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m2 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_20_P_m2_i0_r7 from rfl]; dsimp only [chain_20_P_m2_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2122 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m2 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_20_P_m2_i0_r8 from rfl]; dsimp only [chain_20_P_m2_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (6819 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m2 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_20_P_m2_i0_r9 from rfl]; dsimp only [chain_20_P_m2_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (13643 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m2 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_20_P_m2_i0_r10 from rfl]; dsimp only [chain_20_P_m2_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (3361 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m2 ⟨0, hiv⟩ ⟨7, hck⟩ = chain_20_P_m2_i0_r11 from rfl]; dsimp only [chain_20_P_m2_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (1137 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_20_w10_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_20_P_m2, caps_20_w10_1] using hRle) (by simpa [capsOf_20_P_m2, caps_20_w10_1] using hcap_ne) s hs
      simpa [Whi_20_P_m2] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_20_P_m2_i0_r4_ok
      · exact chain_20_P_m2_i0_r5_ok
      · exact chain_20_P_m2_i0_r6_ok
      · exact chain_20_P_m2_i0_r7_ok
      · exact chain_20_P_m2_i0_r8_ok
      · exact chain_20_P_m2_i0_r9_ok
      · exact chain_20_P_m2_i0_r10_ok
      · exact chain_20_P_m2_i0_r11_ok

def B_mid3_twenty_W_P : ℚ := 884

def chain_20_P_m3_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 135200 / 401,
  Dcell := 169,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21, 5 / 42],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000, 510153 / 25000000],
    B' := 20279 / 20,
    cert := { m := 2027, r := 9 / 10, t := 6 }
  },
  steps := [
    {
      lamPrev := 86975000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 1 / 126, 31 / 2000, 23 / 1000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 119 / 2000, 67 / 1000, 71 / 1000, 21 / 250, 2 / 21, 5 / 42],
        ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 52953 / 100000000, 14121 / 20000000, 4707 / 5000000, 125521 / 100000000, 83681 / 50000000, 4463 / 2000000, 148767 / 50000000, 49589 / 12500000, 10579 / 2000000, 705267 / 100000000, 235089 / 25000000, 510153 / 25000000],
        B' := 49221 / 50,
        cert := { m := 1968, r := 21 / 25, t := 6 }
      },
      closures := [
        ((4, 14), .pdd (641 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .pdd (133 / 2) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 12), .pdd (141) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 13), .pdd (145) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 14), .pdd (149) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 11), .pdd (318) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 12), .pdd (326) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 13), .pdd (334) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 14), .pdd (343) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 10), .pdd (754) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 11), .pdd (771) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 12), .pdd (790) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 13), .pdd (811) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 9), .pdd (1660) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 10), .pdd (1680) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 11), .pdd (1720) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 12), .pdd (1760) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 8), .pdd (3140) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 9), .pdd (3130) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 10), .pdd (3170) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 11), .pdd (3240) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 7), .pdd (8150) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 8), .pdd (7850) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 9), .pdd (7830) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 10), .pdd (7930) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 7), .pdd (17300) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 8), .pdd (16700) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 9), .pdd (16600) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 6), .pdd (49500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 7), .pdd (44400) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 8), .pdd (42700) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 6), .pdd (74800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 7), .pdd (67100) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    },
    {
      lamPrev := 4538300000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 13 / 200, 67 / 1000, 41 / 500, 21 / 250, 17 / 200, 107 / 1000, 5 / 42],
        ds := [2267 / 100000000, 9831 / 100000000, 7999 / 25000000, 56601 / 100000000, 75469 / 100000000, 50313 / 50000000, 134169 / 100000000, 178893 / 100000000, 59631 / 25000000, 318033 / 100000000, 106011 / 25000000, 35337 / 6250000, 11779 / 1562500, 297713 / 25000000, 1587803 / 100000000],
        B' := 96809 / 100,
        cert := { m := 1936, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 13), .pdd (467 / 5) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 14), .pdd (453 / 5) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .pdd (179 / 2) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 11), .pdd (228) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 12), .pdd (216) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 13), .pdd (207) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 14), .pdd (201) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 10), .pdd (582) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 11), .pdd (542) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 12), .pdd (514) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 13), .pdd (493) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 14), .pdd (479) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 9), .pdd (1490) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 10), .pdd (1350) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 11), .pdd (1250) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 12), .pdd (1190) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 13), .pdd (1140) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 8), .pdd (3430) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 9), .pdd (2960) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 10), .pdd (2680) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 11), .pdd (2490) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 12), .pdd (2360) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 7), .pdd (8200) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 8), .pdd (6570) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 9), .pdd (5670) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 10), .pdd (5120) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 11), .pdd (4760) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 7), .pdd (23600) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 8), .pdd (18900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 9), .pdd (16300) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 10), .pdd (14700) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 6), .pdd (49700) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 7), .pdd (34800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 8), .pdd (27900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 9), .pdd (24100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 6), .pdd (137000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 7), .pdd (95800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 8), .pdd (76800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 5), .pdd (739000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 6), .pdd (397000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 7), .pdd (278000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((14, 5), .pdd (740000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((14, 6), .pdd (398000) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    },
    {
      lamPrev := 886110000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 13 / 1000, 9 / 400, 61 / 2000, 87 / 2000, 53 / 1000, 23 / 400, 67 / 1000, 157 / 2000, 21 / 250, 171 / 2000, 43 / 400, 43 / 400, 5 / 42],
        ds := [2267 / 100000000, 9831 / 100000000, 45881 / 100000000, 2447 / 4000000, 81567 / 100000000, 108757 / 100000000, 14501 / 10000000, 193347 / 100000000, 257797 / 100000000, 34373 / 10000000, 458307 / 100000000, 152769 / 25000000, 814769 / 100000000, 1086359 / 100000000, 1448479 / 100000000],
        B' := 19171 / 20,
        cert := { m := 1917, r := 1 / 10, t := 2 }
      },
      closures := [
        ((3, 15), .pdd (263 / 5) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 12), .pdd (137) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 13), .pdd (127) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 14), .pdd (120) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 11), .pdd (361) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 12), .pdd (328) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 13), .pdd (304) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 14), .pdd (286) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (866) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 10), .pdd (734) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 11), .pdd (648) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 12), .pdd (589) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 13), .pdd (545) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 14), .pdd (513) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 8), .pdd (2300) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 9), .pdd (1840) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 10), .pdd (1560) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 11), .pdd (1380) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 12), .pdd (1250) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 13), .pdd (1160) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 7), .pdd (8340) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 8), .pdd (6040) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 9), .pdd (4810) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 10), .pdd (4080) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 11), .pdd (3600) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 12), .pdd (3270) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 7), .pdd (16900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 8), .pdd (12200) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 9), .pdd (9730) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 10), .pdd (8250) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 11), .pdd (7280) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 6), .pdd (50100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 7), .pdd (30600) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 8), .pdd (22100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 9), .pdd (17700) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 10), .pdd (15000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 6), .pdd (117000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 7), .pdd (71800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 8), .pdd (51900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 9), .pdd (41400) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 5), .pdd (741000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 6), .pdd (329000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 7), .pdd (201000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 8), .pdd (146000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 5), .pdd (796000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 6), .pdd (354000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 7), .pdd (216000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((14, 5), .pdd (2270000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((14, 6), .pdd (1010000) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    },
    {
      lamPrev := 341400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 13 / 2000, 7 / 500, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 67 / 1000, 163 / 2000, 21 / 250, 1 / 10, 43 / 400, 43 / 400, 5 / 42],
        ds := [2267 / 100000000, 1463 / 10000000, 22921 / 50000000, 61123 / 100000000, 40749 / 50000000, 13583 / 12500000, 72443 / 50000000, 96591 / 50000000, 257577 / 100000000, 343437 / 100000000, 457917 / 100000000, 610557 / 100000000, 814077 / 100000000, 271359 / 25000000, 1447249 / 100000000],
        B' := 95469 / 100,
        cert := { m := 1909, r := 19 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 14), .pdd (643 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 15), .pdd (304 / 5) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 12), .pdd (157) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 13), .pdd (142) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 14), .pdd (131) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 10), .pdd (407) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 11), .pdd (349) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 12), .pdd (309) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 13), .pdd (280) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 14), .pdd (259) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (1180) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 10), .pdd (966) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 11), .pdd (828) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 12), .pdd (733) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 13), .pdd (664) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 14), .pdd (613) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 7), .pdd (11000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 8), .pdd (7500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 9), .pdd (5710) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 10), .pdd (4670) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 11), .pdd (4000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 12), .pdd (3540) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 6), .pdd (76600) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 7), .pdd (43300) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 8), .pdd (29500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 9), .pdd (22400) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 10), .pdd (18300) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 5), .pdd (748000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 6), .pdd (297000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 7), .pdd (168000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 8), .pdd (115000) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    },
    {
      lamPrev := 231970000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 7 / 1000, 3 / 200, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 21 / 250, 421 / 4000, 43 / 400, 43 / 400, 5 / 42],
        ds := [2267 / 100000000, 1733 / 10000000, 2291 / 5000000, 30547 / 50000000, 81459 / 100000000, 108613 / 100000000, 72409 / 50000000, 193091 / 100000000, 51491 / 20000000, 171637 / 50000000, 457699 / 100000000, 305133 / 50000000, 101711 / 12500000, 542459 / 50000000, 723279 / 50000000],
        B' := 19061 / 20,
        cert := { m := 1906, r := 1 / 10, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 14), .pdd (659 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 15), .pdd (619 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((9, 6), .pdd (49600) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 7), .pdd (27100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 8), .pdd (18100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 9), .pdd (13500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 10), .pdd (10900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 11), .pdd (9190) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 5), .pdd (791000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 6), .pdd (301000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 7), .pdd (164000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 8), .pdd (109000) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    },
    {
      lamPrev := 197040000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 2 / 125, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 169 / 2000, 421 / 4000, 43 / 400, 43 / 400, 5 / 42],
        ds := [2267 / 100000000, 2023 / 10000000, 45797 / 100000000, 61063 / 100000000, 40709 / 50000000, 54279 / 50000000, 18093 / 12500000, 6031 / 3125000, 257323 / 100000000, 171549 / 50000000, 57183 / 12500000, 609953 / 100000000, 813271 / 100000000, 542181 / 50000000, 180727 / 12500000],
        B' := 95157 / 100,
        cert := { m := 1903, r := 7 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 14), .pdd (641 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 15), .pdd (601 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((11, 5), .pdd (740000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 6), .pdd (276000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 7), .pdd (149000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 8), .pdd (98000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 9), .pdd (72700) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    },
    {
      lamPrev := 169920000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 173 / 2000, 421 / 4000, 43 / 400, 43 / 400, 243 / 2000],
        ds := [2267 / 100000000, 2023 / 10000000, 47711 / 100000000, 12723 / 20000000, 4241 / 5000000, 56547 / 50000000, 18849 / 12500000, 201057 / 100000000, 67019 / 25000000, 71487 / 20000000, 476581 / 100000000, 317721 / 50000000, 847257 / 100000000, 1129677 / 100000000, 1506237 / 100000000],
        B' := 3785 / 4,
        cert := { m := 1892, r := 1 / 2, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (322 / 5) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 15), .pdd (301 / 5) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((11, 5), .pdd (750000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 6), .pdd (275000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 7), .pdd (146000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 8), .pdd (95600) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 9), .pdd (70300) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((15, 4), .pdd (66600000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((15, 5), .pdd (10900000) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    },
    {
      lamPrev := 99792000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 33 / 2000, 7 / 250, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400, 217 / 2000, 53 / 400],
        ds := [2267 / 100000000, 2023 / 10000000, 10219 / 20000000, 68127 / 100000000, 90837 / 100000000, 30279 / 25000000, 10093 / 6250000, 107659 / 50000000, 287091 / 100000000, 95697 / 25000000, 102077 / 20000000, 340257 / 50000000, 907353 / 100000000, 241961 / 20000000, 289171 / 12500000],
        B' := 46687 / 50,
        cert := { m := 1867, r := 12 / 25, t := 4 }
      },
      closures := [
        ((4, 11), .pdd (223) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 12), .pdd (191) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 13), .pdd (169) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 14), .pdd (152) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((11, 5), .pdd (832000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 6), .pdd (287000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 7), .pdd (146000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 8), .pdd (92200) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 9), .pdd (66100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((14, 4), .pdd (66900000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((14, 5), .pdd (10000000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((14, 6), .pdd (3440000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((15, 4), .pdd (67400000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((15, 5), .pdd (10100000) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    },
    {
      lamPrev := 28551000000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 3 / 400, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 219 / 2000, 271 / 2000, 143 / 1000],
        ds := [3599 / 100000000, 9449 / 50000000, 66161 / 100000000, 17643 / 20000000, 5881 / 5000000, 156827 / 100000000, 209103 / 100000000, 55761 / 20000000, 371741 / 100000000, 99131 / 20000000, 330437 / 50000000, 440583 / 50000000, 1174889 / 100000000, 1566519 / 100000000, 522173 / 25000000],
        B' := 89981 / 100,
        cert := { m := 1799, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 13), .pdd (911 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 14), .pdd (801 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 15), .pdd (727 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 11), .pdd (309) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 12), .pdd (256) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 13), .pdd (220) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 14), .pdd (193) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((13, 4), .pdd (67500000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 5), .pdd (8110000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 6), .pdd (2410000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 7), .pdd (1110000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((14, 4), .pdd (67300000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((14, 5), .pdd (8080000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((14, 6), .pdd (2400000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((15, 4), .pdd (135000000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((15, 5), .pdd (16200000) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    },
    {
      lamPrev := 959800000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 7 / 500, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125, 307 / 2000],
        ds := [1209 / 10000000, 569 / 1000000, 7587 / 10000000, 2529 / 2500000, 13489 / 10000000, 8993 / 5000000, 11991 / 5000000, 31977 / 10000000, 10659 / 2500000, 3553 / 625000, 37899 / 5000000, 20213 / 2000000, 67377 / 5000000, 179673 / 10000000, 47913 / 2000000],
        B' := 17177 / 20,
        cert := { m := 1717, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 14), .pdd (591 / 10) { m := 1799, r := 0, t := 1 } 900 1 1 10),
        ((2, 15), .pdd (51) { m := 1799, r := 0, t := 1 } 900 0 0 1),
        ((2, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 12), .pdd (236) { m := 1799, r := 0, t := 1 } 900 0 0 1),
        ((3, 13), .pdd (189) { m := 1799, r := 0, t := 1 } 900 0 0 1),
        ((3, 14), .pdd (157) { m := 1799, r := 0, t := 1 } 900 0 0 1),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((13, 4), .pdd (615000000) { m := 1799, r := 0, t := 1 } 900 0 0 1),
        ((13, 5), .pdd (44400000) { m := 1799, r := 0, t := 1 } 900 0 0 1),
        ((13, 6), .pdd (9380000) { m := 1799, r := 0, t := 1 } 900 0 0 1),
        ((13, 7), .pdd (3360000) { m := 1799, r := 0, t := 1 } 900 0 0 1),
        ((14, 4), .pdd (895000000) { m := 1799, r := 0, t := 1 } 900 0 0 1),
        ((14, 5), .pdd (64700000) { m := 1799, r := 0, t := 1 } 900 0 0 1),
        ((14, 6), .pdd (13700000) { m := 1799, r := 0, t := 1 } 900 0 0 1),
        ((15, 3), .pdd (212000000000) { m := 1799, r := 3 / 5, t := 4 } 900 2 95 1000),
        ((15, 4), .pdd (1260000000) { m := 1799, r := 0, t := 1 } 900 0 0 1),
        ((15, 5), .pdd (91000000) { m := 1799, r := 0, t := 1 } 900 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m3_i0_r4_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid3_twenty_W_P (some B_mid2_twenty_W_P) caps_20_w10_1 chain_20_P_m3_i0_r4 = true := by
  decide +kernel

def chain_20_P_m3_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 171200000 / 21691,
  Dcell := 3210,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000],
    B' := 100657 / 100,
    cert := { m := 2013, r := 7 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 33712000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 17 / 2000, 33 / 2000, 1 / 40, 61 / 2000, 19 / 500, 89 / 2000, 109 / 2000, 8 / 125, 67 / 1000, 153 / 2000, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 7781 / 100000000, 18847 / 100000000, 52899 / 100000000, 70533 / 100000000, 23511 / 25000000, 7837 / 6250000, 16719 / 10000000, 5573 / 2500000, 297227 / 100000000, 396303 / 100000000, 105681 / 20000000, 704541 / 100000000, 939389 / 100000000],
        B' := 24374 / 25,
        cert := { m := 1949, r := 23 / 25, t := 6 }
      },
      closures := [
        ((3, 16), .pdd (371 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 14), .pdd (353 / 5) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .pdd (377 / 5) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 12), .pdd (143) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 13), .pdd (145) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 14), .pdd (155) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 11), .pdd (379) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 12), .pdd (383) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 13), .pdd (388) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 14), .pdd (413) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 9), .pdd (866) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 10), .pdd (859) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 11), .pdd (862) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 12), .pdd (871) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 13), .pdd (883) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 9), .pdd (2060) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 10), .pdd (2040) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 11), .pdd (2050) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 12), .pdd (2070) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 8), .pdd (4010) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 9), .pdd (3890) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 10), .pdd (3860) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 11), .pdd (3870) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 7), .pdd (8340) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 8), .pdd (7760) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 9), .pdd (7530) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 10), .pdd (7470) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 7), .pdd (22900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 8), .pdd (21300) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 9), .pdd (20600) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 6), .pdd (50000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 7), .pdd (42800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 8), .pdd (39900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 6), .pdd (104000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 7), .pdd (88600) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    },
    {
      lamPrev := 1429400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 1 / 80, 41 / 2000, 61 / 2000, 37 / 1000, 91 / 2000, 109 / 2000, 67 / 1000, 17 / 250, 21 / 250, 21 / 250, 191 / 2000, 43 / 400],
        ds := [2267 / 100000000, 9831 / 100000000, 25133 / 50000000, 33511 / 50000000, 89363 / 100000000, 119151 / 100000000, 158869 / 100000000, 105913 / 50000000, 56487 / 20000000, 376581 / 100000000, 125527 / 25000000, 334739 / 50000000, 446319 / 50000000, 238037 / 20000000],
        B' := 46839 / 50,
        cert := { m := 1873, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 15), .pdd (487 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 13), .pdd (115) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 14), .pdd (115) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 11), .pdd (274) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 12), .pdd (254) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 13), .pdd (240) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 14), .pdd (240) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 10), .pdd (761) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 11), .pdd (691) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 12), .pdd (642) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 13), .pdd (606) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 14), .pdd (606) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 8), .pdd (2290) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 9), .pdd (1900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 10), .pdd (1670) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 11), .pdd (1520) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 12), .pdd (1410) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 13), .pdd (1330) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 8), .pdd (4790) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 9), .pdd (3990) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 10), .pdd (3500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 11), .pdd (3180) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 12), .pdd (2950) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 7), .pdd (10900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 8), .pdd (8340) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 9), .pdd (6940) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 10), .pdd (6080) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 11), .pdd (5520) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 6), .pdd (49800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 7), .pdd (32800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 8), .pdd (25000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 9), .pdd (20800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 10), .pdd (18300) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 6), .pdd (70700) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 7), .pdd (46500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 8), .pdd (35500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 9), .pdd (29500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 6), .pdd (214000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 7), .pdd (140000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 8), .pdd (107000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 5), .pdd (742000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 6), .pdd (365000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 7), .pdd (240000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((14, 5), .pdd (1230000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((14, 6), .pdd (607000) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    },
    {
      lamPrev := 31412000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 400, 3 / 400, 9 / 500, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400, 249 / 2000],
        ds := [2499 / 100000000, 9999 / 50000000, 67353 / 100000000, 17961 / 20000000, 119741 / 100000000, 31931 / 20000000, 106437 / 50000000, 35479 / 12500000, 378443 / 100000000, 504591 / 100000000, 672789 / 100000000, 224263 / 25000000, 119607 / 10000000, 1594761 / 100000000],
        B' := 89359 / 100,
        cert := { m := 1787, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 13), .pdd (458 / 5) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 14), .pdd (851 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 15), .pdd (809 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 11), .pdd (265) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 12), .pdd (222) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 13), .pdd (193) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 14), .pdd (179) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 10), .pdd (819) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 11), .pdd (658) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 12), .pdd (553) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 13), .pdd (479) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 14), .pdd (445) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (2570) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 10), .pdd (1940) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 11), .pdd (1560) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 12), .pdd (1310) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 13), .pdd (1140) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 14), .pdd (1060) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 8), .pdd (8360) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 9), .pdd (5780) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 10), .pdd (4370) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 11), .pdd (3510) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 12), .pdd (2950) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 13), .pdd (2560) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 7), .pdd (29800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 8), .pdd (18000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 9), .pdd (12400) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 10), .pdd (9380) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 11), .pdd (7540) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 12), .pdd (6330) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 6), .pdd (127000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 7), .pdd (60700) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 8), .pdd (36500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 9), .pdd (25200) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 10), .pdd (19100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 11), .pdd (15300) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 6), .pdd (245000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 7), .pdd (117000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 8), .pdd (70600) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 9), .pdd (48800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 10), .pdd (36900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 5), .pdd (1420000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 6), .pdd (448000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 7), .pdd (214000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 8), .pdd (129000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 9), .pdd (89000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 5), .pdd (2440000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 6), .pdd (768000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 7), .pdd (367000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 8), .pdd (221000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 5), .pdd (6270000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 6), .pdd (1970000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 7), .pdd (945000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((14, 4), .pdd (66500000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((14, 5), .pdd (8700000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((14, 6), .pdd (2740000) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    },
    {
      lamPrev := 418220000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125],
        ds := [1209 / 10000000, 5989 / 10000000, 3993 / 5000000, 10649 / 10000000, 14199 / 10000000, 18933 / 10000000, 5049 / 2000000, 1683 / 500000, 561 / 125000, 59841 / 10000000, 79789 / 10000000, 53193 / 5000000, 141849 / 10000000, 47283 / 2500000],
        B' := 4232 / 5,
        cert := { m := 1692, r := 4 / 5, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 14), .pdd (417 / 10) { m := 1787, r := 0, t := 1 } 894 0 0 1),
        ((2, 15), .pdd (383 / 10) { m := 1787, r := 0, t := 1 } 894 0 0 1),
        ((2, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 12), .pdd (155) { m := 1787, r := 0, t := 1 } 894 0 0 1),
        ((3, 13), .pdd (129) { m := 1787, r := 0, t := 1 } 894 0 0 1),
        ((3, 14), .pdd (115) { m := 1787, r := 0, t := 1 } 894 0 0 1),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((13, 4), .pdd (136000000) { m := 1787, r := 0, t := 1 } 894 0 0 1),
        ((13, 5), .pdd (14200000) { m := 1787, r := 0, t := 1 } 894 0 0 1),
        ((13, 6), .pdd (3750000) { m := 1787, r := 0, t := 1 } 894 0 0 1),
        ((13, 7), .pdd (1570000) { m := 1787, r := 0, t := 1 } 894 0 0 1),
        ((14, 4), .pdd (198000000) { m := 1787, r := 0, t := 1 } 894 0 0 1),
        ((14, 5), .pdd (20700000) { m := 1787, r := 0, t := 1 } 894 0 0 1),
        ((14, 6), .pdd (5470000) { m := 1787, r := 0, t := 1 } 894 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m3_i0_r5_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid3_twenty_W_P (some B_mid2_twenty_W_P) caps_20_w10_1 chain_20_P_m3_i0_r5 = true := by
  decide +kernel

def chain_20_P_m3_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 1951360000 / 10529,
  Dcell := 60980,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000],
    B' := 99417 / 100,
    cert := { m := 1988, r := 17 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 7895400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 21 / 2000, 17 / 1000, 1 / 40, 7 / 200, 89 / 2000, 51 / 1000, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 21 / 250],
        ds := [2267 / 100000000, 9831 / 100000000, 7999 / 25000000, 55257 / 100000000, 18419 / 25000000, 19647 / 20000000, 130981 / 100000000, 87321 / 50000000, 232857 / 100000000, 310477 / 100000000, 41397 / 10000000, 551961 / 100000000, 735949 / 100000000],
        B' := 18957 / 20,
        cert := { m := 1895, r := 7 / 10, t := 6 }
      },
      closures := [
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .pdd (81 / 2) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 13), .pdd (185 / 2) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 14), .pdd (193 / 2) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 12), .pdd (202) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 13), .pdd (211) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 14), .pdd (220) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 10), .pdd (410) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 11), .pdd (398) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 12), .pdd (404) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 13), .pdd (422) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 14), .pdd (441) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 9), .pdd (888) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 10), .pdd (845) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 11), .pdd (820) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 12), .pdd (834) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 13), .pdd (871) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 8), .pdd (2300) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 9), .pdd (2120) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 10), .pdd (2020) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 11), .pdd (1960) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 12), .pdd (1990) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 8), .pdd (6370) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 9), .pdd (5870) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 10), .pdd (5590) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 11), .pdd (5420) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 7), .pdd (12100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 8), .pdd (10500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 9), .pdd (9690) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 10), .pdd (9220) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 7), .pdd (38800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 8), .pdd (33800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 9), .pdd (31200) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 6), .pdd (62700) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 7), .pdd (49100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 8), .pdd (42800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 6), .pdd (192000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 7), .pdd (151000) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    },
    {
      lamPrev := 76889000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 87 / 1000, 421 / 4000, 43 / 400],
        ds := [2267 / 100000000, 2023 / 10000000, 8451 / 12500000, 2817 / 3125000, 120193 / 100000000, 80129 / 50000000, 106839 / 50000000, 56981 / 20000000, 189937 / 50000000, 506499 / 100000000, 675333 / 100000000, 225111 / 25000000, 75037 / 6250000],
        B' := 88421 / 100,
        cert := { m := 1768, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 14), .pdd (739 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 15), .pdd (713 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 12), .pdd (199) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 13), .pdd (188) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 14), .pdd (179) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 10), .pdd (522) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 11), .pdd (437) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 12), .pdd (393) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 13), .pdd (370) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 14), .pdd (353) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (1560) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 10), .pdd (1240) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 11), .pdd (1040) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 12), .pdd (932) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 13), .pdd (877) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 14), .pdd (837) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 8), .pdd (4760) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 9), .pdd (3510) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 10), .pdd (2790) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 11), .pdd (2330) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 12), .pdd (2100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 13), .pdd (1970) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 7), .pdd (15700) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 8), .pdd (10200) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 9), .pdd (7520) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 10), .pdd (5980) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 11), .pdd (5010) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 12), .pdd (4500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 6), .pdd (59900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 7), .pdd (31900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 8), .pdd (20800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 9), .pdd (15300) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 10), .pdd (12200) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 11), .pdd (10200) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 6), .pdd (116000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 7), .pdd (61600) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 8), .pdd (40200) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 9), .pdd (29600) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 10), .pdd (23500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 5), .pdd (739000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 6), .pdd (270000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 7), .pdd (144000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 8), .pdd (93900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 9), .pdd (69100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 5), .pdd (990000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 6), .pdd (362000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 7), .pdd (193000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 8), .pdd (126000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 5), .pdd (2550000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 6), .pdd (932000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((13, 7), .pdd (497000) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    },
    {
      lamPrev := 132460000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000],
        ds := [1209 / 10000000, 6213 / 10000000, 1657 / 2000000, 11047 / 10000000, 1473 / 1000000, 491 / 250000, 26187 / 10000000, 34917 / 10000000, 46557 / 10000000, 15519 / 2500000, 82769 / 10000000, 110359 / 10000000, 73573 / 5000000],
        B' := 20847 / 25,
        cert := { m := 1667, r := 19 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 14), .pdd (273 / 10) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((2, 15), .pdd (129 / 5) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((2, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 12), .pdd (437 / 5) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((3, 13), .pdd (402 / 5) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((3, 14), .pdd (376 / 5) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 11), .pdd (262) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((4, 12), .pdd (230) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((4, 13), .pdd (211) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((4, 14), .pdd (198) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((11, 5), .pdd (1000000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((11, 6), .pdd (366000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((11, 7), .pdd (190000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((11, 8), .pdd (120000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((11, 9), .pdd (85300) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((13, 4), .pdd (15200000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((13, 5), .pdd (2730000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((13, 6), .pdd (999000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((13, 7), .pdd (518000) { m := 1768, r := 0, t := 1 } 885 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m3_i0_r6_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid3_twenty_W_P (some B_mid2_twenty_W_P) caps_20_w10_1 chain_20_P_m3_i0_r6 = true := by
  decide +kernel

def chain_20_P_m3_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 4634468000 / 1061,
  Dcell := 1158617,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000],
    B' := 48863 / 50,
    cert := { m := 1954, r := 13 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1174000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 13 / 1000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 133 / 2000, 67 / 1000, 21 / 250, 21 / 250],
        ds := [2267 / 100000000, 9831 / 100000000, 27747 / 50000000, 9317 / 12500000, 49691 / 50000000, 13251 / 10000000, 176681 / 100000000, 9423 / 4000000, 3141 / 1000000, 1047 / 250000, 349 / 62500, 372267 / 50000000],
        B' := 89789 / 100,
        cert := { m := 1795, r := 39 / 50, t := 6 }
      },
      closures := [
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 15), .pdd (481 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 13), .pdd (118) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 14), .pdd (119) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 11), .pdd (248) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 12), .pdd (246) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 13), .pdd (247) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 14), .pdd (248) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 10), .pdd (638) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 11), .pdd (626) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 12), .pdd (621) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 13), .pdd (622) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 14), .pdd (626) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 9), .pdd (1600) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 10), .pdd (1480) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 11), .pdd (1450) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 12), .pdd (1440) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 13), .pdd (1440) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 8), .pdd (3710) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 9), .pdd (3180) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 10), .pdd (2930) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 11), .pdd (2880) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 12), .pdd (2860) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 7), .pdd (8340) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 8), .pdd (6610) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 9), .pdd (5650) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 10), .pdd (5220) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 11), .pdd (5120) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 7), .pdd (25700) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 8), .pdd (20400) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 9), .pdd (17500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 10), .pdd (16100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 6), .pdd (50200) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 7), .pdd (34700) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 8), .pdd (27500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 9), .pdd (23500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 6), .pdd (152000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 7), .pdd (105000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((12, 8), .pdd (83000) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    },
    {
      lamPrev := 419280000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000],
        ds := [1209 / 10000000, 6493 / 10000000, 4329 / 5000000, 2309 / 2000000, 7697 / 5000000, 10263 / 5000000, 3421 / 1250000, 36491 / 10000000, 9731 / 2000000, 32437 / 5000000, 86499 / 10000000, 115333 / 10000000],
        B' := 20461 / 25,
        cert := { m := 1636, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 14), .pdd (113 / 2) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((2, 15), .pdd (509 / 10) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((2, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 12), .pdd (207) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((3, 13), .pdd (177) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((3, 14), .pdd (156) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 11), .pdd (658) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((4, 12), .pdd (544) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((4, 13), .pdd (466) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((4, 14), .pdd (410) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 10), .pdd (2080) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((5, 11), .pdd (1640) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((5, 12), .pdd (1350) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((5, 13), .pdd (1160) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((5, 14), .pdd (1020) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (6990) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((6, 10), .pdd (4930) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((6, 11), .pdd (3880) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((6, 12), .pdd (3210) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((6, 13), .pdd (2750) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((6, 14), .pdd (2420) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((7, 8), .pdd (25700) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((7, 9), .pdd (15700) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((7, 10), .pdd (11100) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((7, 11), .pdd (8730) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((7, 12), .pdd (7220) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((7, 13), .pdd (6180) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((8, 7), .pdd (107000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((8, 8), .pdd (55100) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((8, 9), .pdd (33700) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((8, 10), .pdd (23800) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((8, 11), .pdd (18700) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((8, 12), .pdd (15500) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((9, 6), .pdd (554000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((9, 7), .pdd (217000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((9, 8), .pdd (112000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((9, 9), .pdd (68600) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((9, 10), .pdd (48400) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((9, 11), .pdd (38100) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((10, 6), .pdd (1070000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((10, 7), .pdd (419000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((10, 8), .pdd (216000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((10, 9), .pdd (133000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((10, 10), .pdd (93600) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((11, 5), .pdd (8180000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((11, 6), .pdd (1960000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((11, 7), .pdd (766000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((11, 8), .pdd (395000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((11, 9), .pdd (242000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((12, 5), .pdd (14000000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((12, 6), .pdd (3360000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((12, 7), .pdd (1310000) { m := 1795, r := 0, t := 1 } 898 0 0 1),
        ((12, 8), .pdd (678000) { m := 1795, r := 0, t := 1 } 898 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m3_i0_r7_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid3_twenty_W_P (some B_mid2_twenty_W_P) caps_20_w10_1 chain_20_P_m3_i0_r7 = true := by
  decide +kernel

def chain_20_P_m3_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 234812928000 / 2273,
  Dcell := 22013712,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000],
    B' := 95621 / 100,
    cert := { m := 1912, r := 21 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 114860000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 33 / 2000, 1 / 40, 73 / 2000, 179 / 4000, 53 / 1000, 247 / 4000, 67 / 1000, 163 / 2000, 21 / 250],
        ds := [2267 / 100000000, 2023 / 10000000, 18939 / 25000000, 101009 / 100000000, 134679 / 100000000, 179573 / 100000000, 239431 / 100000000, 159621 / 50000000, 53207 / 12500000, 283771 / 50000000, 756723 / 100000000],
        B' := 21147 / 25,
        cert := { m := 1691, r := 19 / 25, t := 6 }
      },
      closures := [
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 14), .pdd (657 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 15), .pdd (639 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 12), .pdd (174) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 13), .pdd (165) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 14), .pdd (159) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 10), .pdd (412) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 11), .pdd (375) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 12), .pdd (351) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 13), .pdd (334) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 14), .pdd (321) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (1080) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 10), .pdd (953) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 11), .pdd (869) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 12), .pdd (813) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 13), .pdd (773) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 14), .pdd (744) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 8), .pdd (2920) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 9), .pdd (2440) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 10), .pdd (2150) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 11), .pdd (1960) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 12), .pdd (1830) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 13), .pdd (1740) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 7), .pdd (8680) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 8), .pdd (6260) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 9), .pdd (5230) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 10), .pdd (4610) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 11), .pdd (4200) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 12), .pdd (3930) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 7), .pdd (21400) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 8), .pdd (15500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 9), .pdd (12900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 10), .pdd (11400) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 11), .pdd (10400) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 6), .pdd (58000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 7), .pdd (34100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 8), .pdd (24600) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 9), .pdd (20500) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 10), .pdd (18100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 6), .pdd (155000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 7), .pdd (91200) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 8), .pdd (65800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((11, 9), .pdd (54900) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m3_i0_r8_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid3_twenty_W_P (some B_mid2_twenty_W_P) caps_20_w10_1 chain_20_P_m3_i0_r8 = true := by
  decide +kernel

def chain_20_P_m3_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 4780120240000 / 1949,
  Dcell := 418260521,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000],
    B' := 93127 / 100,
    cert := { m := 1862, r := 27 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 7591100000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000],
        ds := [4899 / 100000000, 9799 / 25000000, 96881 / 100000000, 5167 / 4000000, 86117 / 50000000, 114823 / 50000000, 61239 / 20000000, 20413 / 5000000, 544347 / 100000000, 181449 / 25000000],
        B' := 19868 / 25,
        cert := { m := 1589, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 16), .pdd (379 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 13), .pdd (112) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 14), .pdd (102) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 15), .pdd (951 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 11), .pdd (346) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 12), .pdd (301) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 13), .pdd (270) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 14), .pdd (247) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 10), .pdd (1030) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 11), .pdd (861) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 12), .pdd (749) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 13), .pdd (671) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 14), .pdd (613) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (3070) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 10), .pdd (2440) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 11), .pdd (2040) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 12), .pdd (1780) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 13), .pdd (1590) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 14), .pdd (1460) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 8), .pdd (9430) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 9), .pdd (6910) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 10), .pdd (5490) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 11), .pdd (4590) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 12), .pdd (4000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 13), .pdd (3580) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 7), .pdd (31300) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 8), .pdd (20300) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 9), .pdd (14800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 10), .pdd (11800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 11), .pdd (9860) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 12), .pdd (8580) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 6), .pdd (121000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 7), .pdd (63600) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 8), .pdd (41200) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 9), .pdd (30200) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 10), .pdd (23900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 11), .pdd (20000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 6), .pdd (234000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 7), .pdd (123000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 8), .pdd (79600) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 9), .pdd (58300) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((10, 10), .pdd (46300) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m3_i0_r9_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid3_twenty_W_P (some B_mid2_twenty_W_P) caps_20_w10_1 chain_20_P_m3_i0_r9 = true := by
  decide +kernel

def chain_20_P_m3_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 1271511983520000 / 3361,
  Dcell := 7946949897,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000],
    B' := 92131 / 100,
    cert := { m := 1842, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 345270000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800],
        ds := [1209 / 10000000, 7483 / 10000000, 4989 / 5000000, 2661 / 2000000, 887 / 500000, 11827 / 5000000, 31539 / 10000000, 42053 / 10000000, 56071 / 10000000],
        B' := 19457 / 25,
        cert := { m := 1556, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 14), .pdd (73) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((2, 15), .pdd (129 / 2) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((2, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 12), .pdd (279) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 13), .pdd (233) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 14), .pdd (201) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 11), .pdd (915) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 12), .pdd (734) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 13), .pdd (614) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 14), .pdd (529) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 10), .pdd (2990) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 11), .pdd (2270) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 12), .pdd (1830) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 13), .pdd (1530) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 14), .pdd (1320) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (10100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 10), .pdd (7100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 11), .pdd (5400) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 12), .pdd (4330) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 13), .pdd (3620) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 14), .pdd (3120) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 8), .pdd (35900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 9), .pdd (22700) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 10), .pdd (16000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 11), .pdd (12100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 12), .pdd (9750) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 13), .pdd (8150) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 7), .pdd (144000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 8), .pdd (77100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 9), .pdd (48700) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 10), .pdd (34300) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 11), .pdd (26100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 12), .pdd (20900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 6), .pdd (718000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 7), .pdd (293000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 8), .pdd (157000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 9), .pdd (99000) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 10), .pdd (69700) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((9, 11), .pdd (53000) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m3_i0_r10_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid3_twenty_W_P (some B_mid2_twenty_W_P) caps_20_w10_1 chain_20_P_m3_i0_r10 = true := by
  decide +kernel

def chain_20_P_m3_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 9319220711857520000 / 1137,
  Dcell := 116490258898219,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000],
    B' := 47859 / 50,
    cert := { m := 1914, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 8436600000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 1 / 100, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000],
        ds := [4899 / 100000000, 4387 / 12500000, 53589 / 50000000, 28581 / 20000000, 9527 / 5000000, 127027 / 50000000, 338739 / 100000000, 451653 / 100000000],
        B' := 83859 / 100,
        cert := { m := 1677, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 16), .pdd (377 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 13), .pdd (107) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 14), .pdd (979 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 15), .pdd (913 / 10) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 11), .pdd (327) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 12), .pdd (286) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 13), .pdd (257) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 14), .pdd (236) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 10), .pdd (966) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 11), .pdd (814) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 12), .pdd (712) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 13), .pdd (640) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 14), .pdd (587) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (2870) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 10), .pdd (2290) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 11), .pdd (1930) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 12), .pdd (1690) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 13), .pdd (1520) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((6, 14), .pdd (1390) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 8), .pdd (8740) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 9), .pdd (6460) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 10), .pdd (5160) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 11), .pdd (4350) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 12), .pdd (3800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((7, 13), .pdd (3420) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 7), .pdd (28700) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 8), .pdd (18800) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 9), .pdd (13900) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 10), .pdd (11100) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 11), .pdd (9330) { m := 1802, r := 0, t := 1 } 901 0 0 1),
        ((8, 12), .pdd (8160) { m := 1802, r := 0, t := 1 } 901 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m3_i0_r11_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid3_twenty_W_P (some B_mid2_twenty_W_P) caps_20_w10_1 chain_20_P_m3_i0_r11 = true := by
  decide +kernel

private def Wlo_20_P_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_20_P_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 10

private def capsOf_20_P_m3 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_20_w10_1

private def chainOf_20_P_m3 (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_20_P_m3_i0_r4
  | _, 1 => chain_20_P_m3_i0_r5
  | _, 2 => chain_20_P_m3_i0_r6
  | _, 3 => chain_20_P_m3_i0_r7
  | _, 4 => chain_20_P_m3_i0_r8
  | _, 5 => chain_20_P_m3_i0_r9
  | _, 6 => chain_20_P_m3_i0_r10
  | _, _ => chain_20_P_m3_i0_r11

private def ivList_20_P_m3 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_twenty_W_P_m3
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_twenty_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 20 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid3_twenty_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_twenty_W_P primes_twenty_W_P
    851 16 55 1000 modulus_twenty_W_P primes_twenty_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_twenty_W_P.toFinset, q) = NQ_twenty_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_twenty_W_P_eq.symm)
  have hdvd : 232792560 * NQ_twenty_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_20_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 20) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_twenty_W_P) (Q := primes_twenty_W_P.toFinset) (facs := facsBase20)
    (tab := GcdShiftGen.dmaxTable 20) (Mn := StagedCells.sharpM_20)
    (B_mid := B_mid3_twenty_W_P) (B_prior := (some B_mid2_twenty_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_20_ok hdvd GcdShiftGen.checkDmaxTable_20_ok sharpM_20_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_twenty_W_P_m2 hprev hprime_divs v hv hprim)
    ivList_20_P_m3 Wlo_20_P_m3 Whi_20_P_m3 capsOf_20_P_m3 (fun _ => Fin 8) chainOf_20_P_m3
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_20_P_m3], by norm_num [Wlo_20_P_m3]; linarith, by norm_num [Whi_20_P_m3]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 20 := by
      have h := LonelyRunner.rieszDelta_twenty_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 20) (r_hi := 11) (by omega) hδ
      scCap20 116490258898219 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap20 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap20 r a ≤ (chainOf_20_P_m3 iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap20 4 a ≤ 169 := scCap20_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 5 a ≤ 3210 := scCap20_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 6 a ≤ 60980 := scCap20_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 7 a ≤ 1158617 := scCap20_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 8 a ≤ 22013712 := scCap20_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 9 a ≤ 418260521 := scCap20_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 10 a ≤ 7946949897 := scCap20_P_rowCap_10 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 11 a ≤ 116490258898219 := scCap20_P_rowCap_11 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_20_P_m3 iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 20) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_20_P_m3 iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_20_P_m3 iv ⟨7, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨7, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_20_P_m3 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_20_P_m3_i0_r4 from rfl]; dsimp only [chain_20_P_m3_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (802) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m3 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_20_P_m3_i0_r5 from rfl]; dsimp only [chain_20_P_m3_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (65073 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m3 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_20_P_m3_i0_r6 from rfl]; dsimp only [chain_20_P_m3_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (10529 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m3 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_20_P_m3_i0_r7 from rfl]; dsimp only [chain_20_P_m3_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2122 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m3 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_20_P_m3_i0_r8 from rfl]; dsimp only [chain_20_P_m3_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (6819 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m3 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_20_P_m3_i0_r9 from rfl]; dsimp only [chain_20_P_m3_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (13643 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m3 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_20_P_m3_i0_r10 from rfl]; dsimp only [chain_20_P_m3_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (3361 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m3 ⟨0, hiv⟩ ⟨7, hck⟩ = chain_20_P_m3_i0_r11 from rfl]; dsimp only [chain_20_P_m3_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (1137 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_20_w10_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_20_P_m3, caps_20_w10_1] using hRle) (by simpa [capsOf_20_P_m3, caps_20_w10_1] using hcap_ne) s hs
      simpa [Whi_20_P_m3] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_20_P_m3_i0_r4_ok
      · exact chain_20_P_m3_i0_r5_ok
      · exact chain_20_P_m3_i0_r6_ok
      · exact chain_20_P_m3_i0_r7_ok
      · exact chain_20_P_m3_i0_r8_ok
      · exact chain_20_P_m3_i0_r9_ok
      · exact chain_20_P_m3_i0_r10_ok
      · exact chain_20_P_m3_i0_r11_ok

def B_mid4_twenty_W_P : ℚ := 882

def chain_20_P_m4_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 135200 / 401,
  Dcell := 169,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21, 5 / 42],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000, 510153 / 25000000],
    B' := 20279 / 20,
    cert := { m := 2027, r := 9 / 10, t := 6 }
  },
  steps := [
    {
      lamPrev := 86975000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 1 / 126, 31 / 2000, 3 / 125, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 123 / 2000, 67 / 1000, 37 / 500, 21 / 250, 2 / 21, 5 / 42],
        ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 52953 / 100000000, 14121 / 20000000, 4707 / 5000000, 125521 / 100000000, 83681 / 50000000, 4463 / 2000000, 148767 / 50000000, 49589 / 12500000, 10579 / 2000000, 705267 / 100000000, 235089 / 25000000, 510153 / 25000000],
        B' := 49221 / 50,
        cert := { m := 1968, r := 21 / 25, t := 6 }
      },
      closures := [
        ((4, 14), .pdd (179 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .pdd (203 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((5, 12), .pdd (146 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (339 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (193 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((6, 11), .pdd (306 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (363 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (421 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (959 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (122) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (149) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (176) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (204) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (215) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (271) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (331) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (393) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (308) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (406) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (513) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (625) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (492) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (686) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (905) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (1140) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (1170) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (1640) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (2160) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (1690) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (2530) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (3520) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (3050) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (4550) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 4538300000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 21 / 2000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 21 / 250, 181 / 2000, 43 / 400, 5 / 42],
        ds := [2267 / 100000000, 9831 / 100000000, 7999 / 25000000, 30663 / 50000000, 81769 / 100000000, 54513 / 50000000, 145369 / 100000000, 96913 / 50000000, 51687 / 20000000, 17229 / 5000000, 459441 / 100000000, 612589 / 100000000, 408393 / 50000000, 136131 / 12500000, 45377 / 3125000],
        B' := 48093 / 50,
        cert := { m := 1923, r := 18 / 25, t := 4 }
      },
      closures := [
        ((2, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 16), .pdd (153 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 13), .pdd (47 / 2) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (253 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .pdd (273 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((5, 11), .pdd (207 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (227 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (493 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (53) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((6, 10), .pdd (941 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (104) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (115) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (124) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (134) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (194) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (218) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (242) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (265) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (288) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (336) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (384) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (433) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (480) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (527) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (505) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (585) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (669) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (752) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (835) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (1600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (1850) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (2110) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (2380) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (1840) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (2150) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (2490) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (2850) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (5560) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (6490) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (7530) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 5), .pdd (10700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (12100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (14200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 5), .pdd (13900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 6), .pdd (15800) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 475250000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 13 / 1000, 1 / 40, 9 / 250, 179 / 4000, 53 / 1000, 247 / 4000, 67 / 1000, 163 / 2000, 21 / 250, 51 / 500, 43 / 400, 43 / 400, 5 / 42],
        ds := [2267 / 100000000, 9831 / 100000000, 45881 / 100000000, 2447 / 4000000, 81567 / 100000000, 108757 / 100000000, 14501 / 10000000, 193347 / 100000000, 257797 / 100000000, 34373 / 10000000, 458307 / 100000000, 152769 / 25000000, 814769 / 100000000, 1086359 / 100000000, 1448479 / 100000000],
        B' := 19171 / 20,
        cert := { m := 1917, r := 1 / 10, t := 2 }
      },
      closures := [
        ((3, 15), .pdd (93 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 12), .pdd (317 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (327 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (337 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((5, 10), .pdd (123 / 2) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (127 / 2) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (328 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (677 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (349 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((6, 9), .pdd (135) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (139) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (144) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (148) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (153) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (158) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 8), .pdd (297) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (304) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (313) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (323) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (334) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (345) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 7), .pdd (632) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (637) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (652) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (672) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (694) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (717) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 6), .pdd (2570) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (2480) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (2500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (2560) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (2640) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 5), .pdd (10488) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (9180) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (8880) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (8940) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 5), .pdd (23600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (20700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (20000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 341400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 500, 29 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 141 / 2000, 163 / 2000, 21 / 250, 421 / 4000, 43 / 400, 43 / 400, 5 / 42],
        ds := [2267 / 100000000, 12131 / 100000000, 22931 / 50000000, 1223 / 2000000, 40767 / 50000000, 108713 / 100000000, 144951 / 100000000, 193269 / 100000000, 64423 / 25000000, 34359 / 10000000, 11453 / 2500000, 610827 / 100000000, 814437 / 100000000, 1085917 / 100000000, 144789 / 10000000],
        B' := 1913 / 2,
        cert := { m := 1913, r := 0, t := 1 }
      },
      closures := [
        ((2, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 14), .pdd (173 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .pdd (179 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((5, 10), .pdd (329 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (673 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (689 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (353 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (361 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((9, 6), .pdd (1670) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (1570) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (1550) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (1560) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (1590) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (1620) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 5), .pdd (11600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (9760) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (9180) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (9060) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 278140000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 13 / 2000, 3 / 200, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 171 / 2000, 421 / 4000, 43 / 400, 43 / 400, 123 / 1000],
        ds := [2267 / 100000000, 1463 / 10000000, 24473 / 50000000, 32631 / 50000000, 10877 / 12500000, 58011 / 50000000, 19337 / 12500000, 103131 / 50000000, 275017 / 100000000, 36669 / 10000000, 12223 / 2500000, 325947 / 50000000, 869193 / 100000000, 46357 / 4000000, 772617 / 50000000],
        B' := 94617 / 100,
        cert := { m := 1892, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 14), .pdd (88 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .pdd (181 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((9, 6), .pdd (1820) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (1680) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (1640) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (1630) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (1650) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (1670) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 5), .pdd (10700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (8770) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (8110) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (7900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (7880) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((15, 4), .pdd (231000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((15, 5), .pdd (139000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 98978000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 33 / 2000, 29 / 1000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400, 3 / 25, 143 / 1000],
        ds := [2267 / 100000000, 2023 / 10000000, 12511 / 20000000, 83407 / 100000000, 11121 / 10000000, 148281 / 100000000, 49427 / 25000000, 263611 / 100000000, 175741 / 50000000, 468643 / 100000000, 312429 / 50000000, 166629 / 20000000, 1110861 / 100000000, 370287 / 25000000, 1209679 / 50000000],
        B' := 90901 / 100,
        cert := { m := 1818, r := 1 / 50, t := 2 }
      },
      closures := [
        ((2, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 14), .pdd (103 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .pdd (209 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 11), .pdd (411 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 12), .pdd (407 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (203 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (203 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((11, 5), .pdd (16100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (11700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (9940) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (9070) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (8610) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 4), .pdd (233000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 5), .pdd (118000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 6), .pdd (85900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((15, 4), .pdd (258000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((15, 5), .pdd (130000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 2407500000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 13 / 1000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125, 149 / 1000],
        ds := [4899 / 100000000, 1677 / 3125000, 71553 / 100000000, 23851 / 25000000, 63603 / 50000000, 21201 / 12500000, 7067 / 3125000, 150763 / 50000000, 80407 / 20000000, 536047 / 100000000, 71473 / 10000000, 476487 / 50000000, 158829 / 12500000, 52943 / 3125000, 1129451 / 50000000],
        B' := 8761 / 10,
        cert := { m := 1752, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 15), .pdd (72 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((2, 16), .pdd (72 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((2, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 12), .pdd (447 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 13), .pdd (41) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 14), .pdd (381 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 11), .pdd (131) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 12), .pdd (118) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (108) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((13, 4), .pdd (2240000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 5), .pdd (591000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (279000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (174000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 4), .pdd (3270000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 5), .pdd (861000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 6), .pdd (407000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((15, 3), .pdd (78500000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((15, 4), .pdd (5380000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((15, 5), .pdd (1420000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m4_i0_r4_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid4_twenty_W_P (some B_mid3_twenty_W_P) caps_20_w10_1 chain_20_P_m4_i0_r4 = true := by
  decide +kernel

def chain_20_P_m4_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 171200000 / 21691,
  Dcell := 3210,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000],
    B' := 100657 / 100,
    cert := { m := 2013, r := 7 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 33712000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 17 / 2000, 33 / 2000, 1 / 40, 61 / 2000, 39 / 1000, 9 / 200, 109 / 2000, 67 / 1000, 67 / 1000, 2 / 25, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 7781 / 100000000, 18847 / 100000000, 52899 / 100000000, 70533 / 100000000, 23511 / 25000000, 7837 / 6250000, 16719 / 10000000, 5573 / 2500000, 297227 / 100000000, 396303 / 100000000, 105681 / 20000000, 704541 / 100000000, 939389 / 100000000],
        B' := 24374 / 25,
        cert := { m := 1949, r := 23 / 25, t := 6 }
      },
      closures := [
        ((3, 16), .pdd (123 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 14), .pdd (197 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .pdd (23) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((5, 12), .pdd (32) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (183 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (216 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((6, 11), .pdd (731 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (427 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (489 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (115) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (105) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (130) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (156) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (182) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (209) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (202) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (259) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (320) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (383) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (447) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (393) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (504) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (623) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (746) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (482) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (648) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (832) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (1030) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (1550) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (2090) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (2680) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (1690) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (2400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (3240) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (4210) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (6000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 1429400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 13 / 1000, 41 / 2000, 61 / 2000, 77 / 2000, 19 / 400, 109 / 2000, 67 / 1000, 9 / 125, 21 / 250, 21 / 250, 51 / 500, 43 / 400],
        ds := [2267 / 100000000, 9831 / 100000000, 25133 / 50000000, 33511 / 50000000, 89363 / 100000000, 119151 / 100000000, 158869 / 100000000, 105913 / 50000000, 56487 / 20000000, 376581 / 100000000, 125527 / 25000000, 334739 / 50000000, 446319 / 50000000, 238037 / 20000000],
        B' := 46839 / 50,
        cert := { m := 1873, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 15), .pdd (143 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .pdd (157 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 13), .pdd (289 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (321 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((5, 11), .pdd (264 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (284 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (303 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (336 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((6, 9), .pdd (104) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (113) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (123) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (132) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (140) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (156) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 8), .pdd (202) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (222) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (243) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (263) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (283) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (302) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (470) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (517) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (565) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (612) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (658) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (740) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (817) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (983) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (1060) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 6), .pdd (1660) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (1820) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (2010) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (2210) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (2420) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (2880) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (3150) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (3480) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (3830) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (8690) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (9510) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (10500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 5), .pdd (10600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (11000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (12100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 5), .pdd (23700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 6), .pdd (24700) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 31412000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 400, 3 / 400, 37 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 223 / 2000, 17 / 125],
        ds := [2499 / 100000000, 9999 / 50000000, 36379 / 50000000, 97011 / 100000000, 129349 / 100000000, 86233 / 50000000, 45991 / 20000000, 306607 / 100000000, 40881 / 10000000, 13627 / 2500000, 363387 / 50000000, 969033 / 100000000, 258409 / 20000000, 2425257 / 100000000],
        B' := 88091 / 100,
        cert := { m := 1761, r := 41 / 50, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 13), .pdd (112 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 14), .pdd (231 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .pdd (24) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 11), .pdd (51) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 12), .pdd (248 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (243 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (501 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((5, 10), .pdd (132) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (127) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (123) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (121) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (124) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((6, 9), .pdd (333) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (314) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (301) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (292) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (286) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (295) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 8), .pdd (820) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (750) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (706) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (677) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (658) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (644) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 7), .pdd (2020) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (1760) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (1610) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (1520) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (1450) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (1410) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 6), .pdd (5160) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (4110) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (3580) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (3270) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (3080) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (2960) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 6), .pdd (9970) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (7950) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (6920) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (6330) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (5960) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 5), .pdd (27300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (18200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (14500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (12600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (11600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 5), .pdd (46800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (31200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (24900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (21700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 4), .pdd (231000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 5), .pdd (102000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (68100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (54200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 4), .pdd (245000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 5), .pdd (108000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 6), .pdd (72300) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m4_i0_r5_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid4_twenty_W_P (some B_mid3_twenty_W_P) caps_20_w10_1 chain_20_P_m4_i0_r5 = true := by
  decide +kernel

def chain_20_P_m4_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 1951360000 / 10529,
  Dcell := 60980,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000],
    B' := 99417 / 100,
    cert := { m := 1988, r := 17 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 7895400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 21 / 2000, 7 / 400, 1 / 40, 9 / 250, 89 / 2000, 53 / 1000, 11 / 200, 67 / 1000, 141 / 2000, 21 / 250, 21 / 250],
        ds := [2267 / 100000000, 7781 / 100000000, 17023 / 50000000, 55257 / 100000000, 18419 / 25000000, 19647 / 20000000, 130981 / 100000000, 87321 / 50000000, 232857 / 100000000, 310477 / 100000000, 41397 / 10000000, 551961 / 100000000, 735949 / 100000000],
        B' := 94957 / 100,
        cert := { m := 1899, r := 7 / 50, t := 2 }
      },
      closures := [
        ((3, 16), .pdd (67 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 13), .pdd (112 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (259 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .pdd (59 / 2) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((5, 12), .pdd (451 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (266 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (123 / 2) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((6, 10), .pdd (312 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (723 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (85) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (116) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (115) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (137) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (158) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (186) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (219) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (203) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (247) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (293) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (339) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (399) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (482) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (607) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (740) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (878) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (1020) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (818) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (1030) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (1260) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (1490) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (1660) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (2160) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (2730) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (3320) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (2550) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (3330) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (4190) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (7820) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (10200) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 91297000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 91 / 1000, 421 / 4000, 43 / 400],
        ds := [2267 / 100000000, 2023 / 10000000, 8451 / 12500000, 2817 / 3125000, 120193 / 100000000, 80129 / 50000000, 106839 / 50000000, 56981 / 20000000, 189937 / 50000000, 506499 / 100000000, 675333 / 100000000, 225111 / 25000000, 75037 / 6250000],
        B' := 88421 / 100,
        cert := { m := 1768, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 14), .pdd (99 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .pdd (209 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 12), .pdd (423 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (451 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (479 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((5, 10), .pdd (397 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (399 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (417 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (89) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (189 / 2) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((6, 9), .pdd (189) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (188) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (189) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (198) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (211) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (224) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 8), .pdd (433) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (425) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (424) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (426) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (445) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (475) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 7), .pdd (975) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (930) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (913) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (910) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (914) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (955) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 6), .pdd (2200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (1980) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (1890) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (1860) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (1850) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (1860) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 6), .pdd (4260) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (3830) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (3650) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (3590) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (3580) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 5), .pdd (10600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (8370) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (7530) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (7180) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (7050) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 5), .pdd (16900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (13300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (12000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (11400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 5), .pdd (43400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (34300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (30900) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 132460000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000],
        ds := [1209 / 10000000, 6213 / 10000000, 1657 / 2000000, 11047 / 10000000, 1473 / 1000000, 491 / 250000, 26187 / 10000000, 34917 / 10000000, 46557 / 10000000, 15519 / 2500000, 82769 / 10000000, 110359 / 10000000, 73573 / 5000000],
        B' := 20847 / 25,
        cert := { m := 1667, r := 19 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 14), .pdd (134 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((2, 15), .pdd (51 / 2) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((2, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 12), .pdd (429 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 13), .pdd (79) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 14), .pdd (74) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 11), .pdd (257) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 12), .pdd (226) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (208) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (195) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((11, 5), .pdd (954000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (352000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (184000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (116000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (83200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 4), .pdd (14300000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 5), .pdd (2600000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (960000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (501000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m4_i0_r6_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid4_twenty_W_P (some B_mid3_twenty_W_P) caps_20_w10_1 chain_20_P_m4_i0_r6 = true := by
  decide +kernel

def chain_20_P_m4_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 4634468000 / 1061,
  Dcell := 1158617,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000],
    B' := 48863 / 50,
    cert := { m := 1954, r := 13 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1174000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 13 / 1000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 21 / 250],
        ds := [2267 / 100000000, 9831 / 100000000, 27747 / 50000000, 9317 / 12500000, 49691 / 50000000, 13251 / 10000000, 176681 / 100000000, 9423 / 4000000, 3141 / 1000000, 1047 / 250000, 349 / 62500, 372267 / 50000000],
        B' := 89789 / 100,
        cert := { m := 1795, r := 39 / 50, t := 6 }
      },
      closures := [
        ((2, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 15), .pdd (147 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 13), .pdd (297 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (331 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((5, 11), .pdd (239 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (549 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (621 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (347 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((6, 10), .pdd (103) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (121) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (139) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (157) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (175) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (208) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (239) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (279) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (321) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (363) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (364) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (412) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (474) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (555) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (637) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (552) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (633) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (716) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (824) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (965) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (1740) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (2000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (2270) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (2600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (2040) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (2350) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (2690) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (3050) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (6170) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (7100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (8140) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 419280000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000],
        ds := [1209 / 10000000, 6493 / 10000000, 4329 / 5000000, 2309 / 2000000, 7697 / 5000000, 10263 / 5000000, 3421 / 1250000, 36491 / 10000000, 9731 / 2000000, 32437 / 5000000, 86499 / 10000000, 115333 / 10000000],
        B' := 20461 / 25,
        cert := { m := 1636, r := 22 / 25, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 14), .pdd (20) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((2, 15), .pdd (193 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((2, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 12), .pdd (607 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 13), .pdd (287 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 14), .pdd (55) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 11), .pdd (171) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 12), .pdd (160) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (151) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (145) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((5, 10), .pdd (469) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (426) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (397) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (375) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (360) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((6, 9), .pdd (1320) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (1110) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (1010) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (941) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (890) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (853) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 8), .pdd (3850) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (2960) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (2500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (2280) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (2120) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (2000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 7), .pdd (11800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (8260) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (6360) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (5370) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (4890) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (4550) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 6), .pdd (40500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (24100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (16800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (12900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (10900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (9930) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 6), .pdd (78300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (46500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (32500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (25000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (21100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 5), .pdd (324000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (143000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (84900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (59300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (45600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 5), .pdd (555000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (245000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (146000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (102000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m4_i0_r7_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid4_twenty_W_P (some B_mid3_twenty_W_P) caps_20_w10_1 chain_20_P_m4_i0_r7 = true := by
  decide +kernel

def chain_20_P_m4_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 234812928000 / 2273,
  Dcell := 22013712,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000],
    B' := 95621 / 100,
    cert := { m := 1912, r := 21 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 114860000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 67 / 1000, 163 / 2000, 21 / 250],
        ds := [2267 / 100000000, 2023 / 10000000, 18939 / 25000000, 101009 / 100000000, 134679 / 100000000, 179573 / 100000000, 239431 / 100000000, 159621 / 50000000, 53207 / 12500000, 283771 / 50000000, 756723 / 100000000],
        B' := 21147 / 25,
        cert := { m := 1691, r := 19 / 25, t := 6 }
      },
      closures := [
        ((2, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 14), .pdd (92 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .pdd (39 / 2) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 12), .pdd (194 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (208 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (89 / 2) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((5, 10), .pdd (649 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (707 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (382 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (821 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (877 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((6, 9), .pdd (140) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (154) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (168) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (181) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (195) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (208) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 8), .pdd (286) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (316) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (347) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (377) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (408) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (438) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 7), .pdd (588) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (614) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (678) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (744) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (810) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (876) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (1450) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (1520) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (1670) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (1840) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (2000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 6), .pdd (2360) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (2310) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (2410) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (2670) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (2920) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (6310) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (6180) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (6450) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (7130) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m4_i0_r8_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid4_twenty_W_P (some B_mid3_twenty_W_P) caps_20_w10_1 chain_20_P_m4_i0_r8 = true := by
  decide +kernel

def chain_20_P_m4_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 4780120240000 / 1949,
  Dcell := 418260521,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000],
    B' := 93127 / 100,
    cert := { m := 1862, r := 27 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 7591100000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000],
        ds := [4899 / 100000000, 9799 / 25000000, 96881 / 100000000, 5167 / 4000000, 86117 / 50000000, 114823 / 50000000, 61239 / 20000000, 20413 / 5000000, 544347 / 100000000, 181449 / 25000000],
        B' := 19868 / 25,
        cert := { m := 1589, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 16), .pdd (25 / 2) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((2, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 13), .pdd (141 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 14), .pdd (143 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .pdd (291 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 11), .pdd (334 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 12), .pdd (336 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (68) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (69) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((5, 10), .pdd (166) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (166) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (167) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (169) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (171) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((6, 9), .pdd (398) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (394) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (394) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (396) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (401) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (407) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 8), .pdd (925) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (897) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (886) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (886) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (892) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (902) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 7), .pdd (2120) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (1990) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (1920) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (1900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (1900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (1910) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 6), .pdd (4920) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (4310) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (4040) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (3910) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (3870) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (3870) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 6), .pdd (9510) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (8330) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (7800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (7560) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (7480) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m4_i0_r9_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid4_twenty_W_P (some B_mid3_twenty_W_P) caps_20_w10_1 chain_20_P_m4_i0_r9 = true := by
  decide +kernel

def chain_20_P_m4_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 1271511983520000 / 3361,
  Dcell := 7946949897,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000],
    B' := 92131 / 100,
    cert := { m := 1842, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 345270000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800],
        ds := [1209 / 10000000, 7483 / 10000000, 4989 / 5000000, 2661 / 2000000, 887 / 500000, 11827 / 5000000, 31539 / 10000000, 42053 / 10000000, 56071 / 10000000],
        B' := 19457 / 25,
        cert := { m := 1556, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 14), .pdd (102 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((2, 15), .pdd (197 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((2, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 12), .pdd (623 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 13), .pdd (294 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 14), .pdd (563 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 11), .pdd (176) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 12), .pdd (164) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (155) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (148) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((5, 10), .pdd (484) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (439) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (407) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (385) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (368) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((6, 9), .pdd (1310) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (1150) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (1040) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (966) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (912) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (873) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 8), .pdd (3520) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (2940) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (2580) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (2340) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (2170) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (2050) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 7), .pdd (9770) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (7560) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (6320) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (5540) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (5030) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (4670) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 6), .pdd (29200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (19900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (15400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (12800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (11300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (10200) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m4_i0_r10_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid4_twenty_W_P (some B_mid3_twenty_W_P) caps_20_w10_1 chain_20_P_m4_i0_r10 = true := by
  decide +kernel

def chain_20_P_m4_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 9319220711857520000 / 1137,
  Dcell := 116490258898219,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000],
    B' := 47859 / 50,
    cert := { m := 1914, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 8436600000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000],
        ds := [4899 / 100000000, 9799 / 25000000, 53441 / 50000000, 14251 / 10000000, 95007 / 50000000, 253353 / 100000000, 84451 / 25000000, 225203 / 50000000],
        B' := 16753 / 20,
        cert := { m := 1675, r := 3 / 10, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 16), .pdd (12) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((2, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 13), .pdd (269 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 14), .pdd (137 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .pdd (279 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 11), .pdd (631 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 12), .pdd (639 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (324 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (66) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1764, r := 0, t := 1 }),
        ((5, 10), .pdd (156) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (157) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (159) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (161) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (164) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1764, r := 0, t := 1 }),
        ((6, 9), .pdd (372) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (370) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (372) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (377) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (382) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (389) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 8), .pdd (857) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (838) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (834) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (838) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (848) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (861) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 7), .pdd (1940) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (1840) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (1800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (1790) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (1800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (1820) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m4_i0_r11_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid4_twenty_W_P (some B_mid3_twenty_W_P) caps_20_w10_1 chain_20_P_m4_i0_r11 = true := by
  decide +kernel

private def Wlo_20_P_m4 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_20_P_m4 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 10

private def capsOf_20_P_m4 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_20_w10_1

private def chainOf_20_P_m4 (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_20_P_m4_i0_r4
  | _, 1 => chain_20_P_m4_i0_r5
  | _, 2 => chain_20_P_m4_i0_r6
  | _, 3 => chain_20_P_m4_i0_r7
  | _, 4 => chain_20_P_m4_i0_r8
  | _, 5 => chain_20_P_m4_i0_r9
  | _, 6 => chain_20_P_m4_i0_r10
  | _, _ => chain_20_P_m4_i0_r11

private def ivList_20_P_m4 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_twenty_W_P_m4
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_twenty_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 20 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid4_twenty_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_twenty_W_P primes_twenty_W_P
    851 16 55 1000 modulus_twenty_W_P primes_twenty_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_twenty_W_P.toFinset, q) = NQ_twenty_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_twenty_W_P_eq.symm)
  have hdvd : 232792560 * NQ_twenty_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_20_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 20) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_twenty_W_P) (Q := primes_twenty_W_P.toFinset) (facs := facsBase20)
    (tab := GcdShiftGen.dmaxTable 20) (Mn := StagedCells.sharpM_20)
    (B_mid := B_mid4_twenty_W_P) (B_prior := (some B_mid3_twenty_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_20_ok hdvd GcdShiftGen.checkDmaxTable_20_ok sharpM_20_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_twenty_W_P_m3 hprev hprime_divs v hv hprim)
    ivList_20_P_m4 Wlo_20_P_m4 Whi_20_P_m4 capsOf_20_P_m4 (fun _ => Fin 8) chainOf_20_P_m4
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_20_P_m4], by norm_num [Wlo_20_P_m4]; linarith, by norm_num [Whi_20_P_m4]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 20 := by
      have h := LonelyRunner.rieszDelta_twenty_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 20) (r_hi := 11) (by omega) hδ
      scCap20 116490258898219 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap20 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap20 r a ≤ (chainOf_20_P_m4 iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap20 4 a ≤ 169 := scCap20_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 5 a ≤ 3210 := scCap20_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 6 a ≤ 60980 := scCap20_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 7 a ≤ 1158617 := scCap20_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 8 a ≤ 22013712 := scCap20_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 9 a ≤ 418260521 := scCap20_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 10 a ≤ 7946949897 := scCap20_P_rowCap_10 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 11 a ≤ 116490258898219 := scCap20_P_rowCap_11 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_20_P_m4 iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 20) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_20_P_m4 iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_20_P_m4 iv ⟨7, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨7, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_20_P_m4 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_20_P_m4_i0_r4 from rfl]; dsimp only [chain_20_P_m4_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (802) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m4 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_20_P_m4_i0_r5 from rfl]; dsimp only [chain_20_P_m4_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (65073 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m4 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_20_P_m4_i0_r6 from rfl]; dsimp only [chain_20_P_m4_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (10529 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m4 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_20_P_m4_i0_r7 from rfl]; dsimp only [chain_20_P_m4_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2122 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m4 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_20_P_m4_i0_r8 from rfl]; dsimp only [chain_20_P_m4_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (6819 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m4 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_20_P_m4_i0_r9 from rfl]; dsimp only [chain_20_P_m4_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (13643 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m4 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_20_P_m4_i0_r10 from rfl]; dsimp only [chain_20_P_m4_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (3361 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m4 ⟨0, hiv⟩ ⟨7, hck⟩ = chain_20_P_m4_i0_r11 from rfl]; dsimp only [chain_20_P_m4_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (1137 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_20_w10_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_20_P_m4, caps_20_w10_1] using hRle) (by simpa [capsOf_20_P_m4, caps_20_w10_1] using hcap_ne) s hs
      simpa [Whi_20_P_m4] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_20_P_m4_i0_r4_ok
      · exact chain_20_P_m4_i0_r5_ok
      · exact chain_20_P_m4_i0_r6_ok
      · exact chain_20_P_m4_i0_r7_ok
      · exact chain_20_P_m4_i0_r8_ok
      · exact chain_20_P_m4_i0_r9_ok
      · exact chain_20_P_m4_i0_r10_ok
      · exact chain_20_P_m4_i0_r11_ok

def B_mid5_twenty_W_P : ℚ := 851

def chain_20_P_m5_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 135200 / 401,
  Dcell := 169,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21, 5 / 42],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000, 510153 / 25000000],
    B' := 20279 / 20,
    cert := { m := 2027, r := 9 / 10, t := 6 }
  },
  steps := [
    {
      lamPrev := 86975000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 1 / 126, 31 / 2000, 3 / 125, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 31 / 500, 67 / 1000, 149 / 2000, 21 / 250, 2 / 21, 5 / 42],
        ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 52953 / 100000000, 14121 / 20000000, 4707 / 5000000, 125521 / 100000000, 83681 / 50000000, 4463 / 2000000, 148767 / 50000000, 49589 / 12500000, 10579 / 2000000, 705267 / 100000000, 235089 / 25000000, 510153 / 25000000],
        B' := 49221 / 50,
        cert := { m := 1968, r := 21 / 25, t := 6 }
      },
      closures := [
        ((4, 14), .pdd (77 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .pdd (177 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 16), .pdd (104 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 12), .pdd (49 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 13), .pdd (144 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 14), .pdd (166 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 15), .pdd (38) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 11), .pdd (101 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 12), .pdd (609 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 13), .pdd (358 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 14), .pdd (413 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 10), .pdd (492 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 11), .pdd (122) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 12), .pdd (148) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 13), .pdd (174) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 9), .pdd (169) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 10), .pdd (219) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 11), .pdd (273) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 12), .pdd (329) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 8), .pdd (234) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 9), .pdd (320) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 10), .pdd (414) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 11), .pdd (515) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 7), .pdd (348) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 8), .pdd (507) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 9), .pdd (692) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 10), .pdd (896) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 7), .pdd (855) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 8), .pdd (1240) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 9), .pdd (1700) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 6), .pdd (1130) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 7), .pdd (1790) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 8), .pdd (2610) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 6), .pdd (2090) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 7), .pdd (3310) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    },
    {
      lamPrev := 4538300000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 21 / 2000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 21 / 250, 183 / 2000, 43 / 400, 5 / 42],
        ds := [2267 / 100000000, 7781 / 100000000, 17023 / 50000000, 30663 / 50000000, 81769 / 100000000, 54513 / 50000000, 145369 / 100000000, 96913 / 50000000, 51687 / 20000000, 17229 / 5000000, 459441 / 100000000, 612589 / 100000000, 408393 / 50000000, 136131 / 12500000, 45377 / 3125000],
        B' := 48179 / 50,
        cert := { m := 1927, r := 4 / 25, t := 2 }
      },
      closures := [
        ((3, 16), .pdd (27 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 13), .pdd (20) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (109 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .pdd (119 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 16), .pdd (134 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 11), .pdd (341 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 12), .pdd (381 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 13), .pdd (419 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 14), .pdd (457 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 15), .pdd (249 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 10), .pdd (759 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 11), .pdd (861 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 12), .pdd (96) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 13), .pdd (106) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 14), .pdd (115) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 9), .pdd (152) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 10), .pdd (176) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 11), .pdd (199) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 12), .pdd (222) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 13), .pdd (245) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 8), .pdd (256) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 9), .pdd (302) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 10), .pdd (349) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 11), .pdd (396) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 12), .pdd (441) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 7), .pdd (368) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 8), .pdd (445) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 9), .pdd (526) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 10), .pdd (607) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 11), .pdd (688) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 7), .pdd (1160) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 8), .pdd (1410) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 9), .pdd (1660) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 10), .pdd (1920) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 6), .pdd (1260) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 7), .pdd (1570) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 8), .pdd (1900) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 9), .pdd (2240) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 6), .pdd (3820) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 7), .pdd (4730) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 8), .pdd (5730) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 5), .pdd (6370) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 6), .pdd (7930) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 7), .pdd (9830) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 5), .pdd (8720) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 6), .pdd (10900) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    },
    {
      lamPrev := 564300000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 13 / 1000, 1 / 40, 7 / 200, 179 / 4000, 53 / 1000, 247 / 4000, 67 / 1000, 163 / 2000, 21 / 250, 199 / 2000, 43 / 400, 43 / 400, 5 / 42],
        ds := [2267 / 100000000, 9831 / 100000000, 45881 / 100000000, 2447 / 4000000, 81567 / 100000000, 108757 / 100000000, 14501 / 10000000, 193347 / 100000000, 257797 / 100000000, 34373 / 10000000, 458307 / 100000000, 152769 / 25000000, 814769 / 100000000, 1086359 / 100000000, 1448479 / 100000000],
        B' := 19171 / 20,
        cert := { m := 1917, r := 1 / 10, t := 2 }
      },
      closures := [
        ((2, 18), .pdd (819 / 100) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 15), .pdd (31 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 16), .pdd (17) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 12), .pdd (253 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 13), .pdd (133 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (139 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .pdd (293 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((5, 10), .pdd (491 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 11), .pdd (521 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 12), .pdd (55) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 13), .pdd (289 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 14), .pdd (302 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((6, 9), .pdd (496 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 10), .pdd (106) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 11), .pdd (112) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 12), .pdd (118) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 13), .pdd (124) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 14), .pdd (130) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 8), .pdd (209) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 9), .pdd (223) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 10), .pdd (238) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 11), .pdd (252) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 12), .pdd (266) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 13), .pdd (280) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 7), .pdd (423) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 8), .pdd (449) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 9), .pdd (479) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 10), .pdd (510) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 11), .pdd (541) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 12), .pdd (571) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 6), .pdd (1590) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 7), .pdd (1660) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 8), .pdd (1770) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 9), .pdd (1880) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 10), .pdd (2010) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 5), .pdd (6480) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 6), .pdd (6330) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 7), .pdd (6590) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 8), .pdd (7000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 5), .pdd (13200) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 6), .pdd (12900) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 7), .pdd (13400) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    },
    {
      lamPrev := 341400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 29 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 21 / 250, 421 / 4000, 43 / 400, 43 / 400, 3 / 25],
        ds := [2267 / 100000000, 9831 / 100000000, 2331 / 5000000, 777 / 1250000, 82881 / 100000000, 27627 / 25000000, 29469 / 20000000, 9823 / 5000000, 261947 / 100000000, 349263 / 100000000, 116421 / 25000000, 620913 / 100000000, 165577 / 20000000, 1103847 / 100000000, 1471797 / 100000000],
        B' := 95647 / 100,
        cert := { m := 1912, r := 47 / 50, t := 6 }
      },
      closures := [
        ((3, 14), .pdd (149 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 15), .pdd (78 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 16), .pdd (169 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((5, 10), .pdd (531 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 11), .pdd (277 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 12), .pdd (577 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 13), .pdd (60) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 14), .pdd (311 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((9, 6), .pdd (1110) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 7), .pdd (1100) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 8), .pdd (1140) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 9), .pdd (1180) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 10), .pdd (1240) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 11), .pdd (1290) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 5), .pdd (7280) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 6), .pdd (6700) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 7), .pdd (6690) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 8), .pdd (6890) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((15, 4), .pdd (119000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((15, 5), .pdd (86400) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    },
    {
      lamPrev := 277390000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 3 / 200, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 173 / 2000, 421 / 4000, 43 / 400, 43 / 400, 249 / 2000],
        ds := [2267 / 100000000, 9831 / 100000000, 50189 / 100000000, 66919 / 100000000, 44613 / 50000000, 118969 / 100000000, 79313 / 50000000, 105751 / 50000000, 282003 / 100000000, 75201 / 20000000, 501341 / 100000000, 133691 / 20000000, 445637 / 50000000, 594183 / 50000000, 198061 / 12500000],
        B' := 23672 / 25,
        cert := { m := 1893, r := 19 / 25, t := 6 }
      },
      closures := [
        ((3, 14), .pdd (76 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 15), .pdd (79 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 16), .pdd (171 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((11, 5), .pdd (6420) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 6), .pdd (5760) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 7), .pdd (5660) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 8), .pdd (5750) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 9), .pdd (5930) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((15, 4), .pdd (118000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((15, 5), .pdd (82400) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    },
    {
      lamPrev := 106310000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 7 / 1000, 33 / 2000, 57 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400, 3 / 25, 143 / 1000],
        ds := [2267 / 100000000, 1733 / 10000000, 62587 / 100000000, 1669 / 2000000, 111267 / 100000000, 37089 / 25000000, 12363 / 6250000, 52749 / 20000000, 17583 / 5000000, 5861 / 1250000, 312587 / 50000000, 416783 / 50000000, 555711 / 50000000, 1481897 / 100000000, 1209679 / 50000000],
        B' := 91049 / 100,
        cert := { m := 1820, r := 49 / 50, t := 6 }
      },
      closures := [
        ((2, 17), .pdd (451 / 50) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 18), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 14), .pdd (87 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 15), .pdd (179 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 16), .pdd (19) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 11), .pdd (339 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 12), .pdd (343 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 13), .pdd (347 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (351 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .pdd (36) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((11, 5), .pdd (9600) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 6), .pdd (7710) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 7), .pdd (6990) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 8), .pdd (6690) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 9), .pdd (6580) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 4), .pdd (119000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 5), .pdd (70400) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 6), .pdd (56600) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((15, 4), .pdd (132000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((15, 5), .pdd (77900) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    },
    {
      lamPrev := 2793300000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 1 / 80, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125, 59 / 400],
        ds := [2267 / 100000000, 10521 / 20000000, 3507 / 5000000, 1169 / 1250000, 62347 / 50000000, 166259 / 100000000, 221679 / 100000000, 73893 / 25000000, 24631 / 6250000, 262731 / 50000000, 87577 / 12500000, 186831 / 20000000, 62277 / 5000000, 20759 / 1250000, 1107147 / 50000000],
        B' := 4433 / 5,
        cert := { m := 1773, r := 1 / 5, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (62 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 16), .pdd (63 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 17), .pdd (127 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 18), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 12), .pdd (359 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 13), .pdd (67 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 14), .pdd (158 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 15), .pdd (61 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 11), .pdd (103) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 12), .pdd (943 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 13), .pdd (88) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (416 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((13, 4), .pdd (1070000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 5), .pdd (334000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 6), .pdd (176000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 7), .pdd (118000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 4), .pdd (1560000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 5), .pdd (487000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 6), .pdd (256000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((15, 3), .pdd (28800000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((15, 4), .pdd (2710000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((15, 5), .pdd (845000) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    },
    {
      lamPrev := 256210000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125, 623 / 4000],
        ds := [4899 / 100000000, 58639 / 100000000, 39093 / 50000000, 13031 / 12500000, 69499 / 50000000, 185331 / 100000000, 247109 / 100000000, 329479 / 100000000, 219653 / 50000000, 292871 / 50000000, 78099 / 10000000, 1041321 / 100000000, 1388429 / 100000000, 1851239 / 100000000, 2468319 / 100000000],
        B' := 86369 / 100,
        cert := { m := 1727, r := 19 / 50, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1702, r := 0, t := 1 }),
        ((2, 14), .pdd (104 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 15), .pdd (193 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 16), .pdd (94 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1702, r := 0, t := 1 }),
        ((15, 3), .pdd (351000000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((15, 4), .pdd (16500000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((15, 5), .pdd (3380000) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    },
    {
      lamPrev := 25920000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125, 623 / 4000],
        ds := [2249 / 10000000, 1463 / 2500000, 7803 / 10000000, 2601 / 2500000, 13873 / 10000000, 9249 / 5000000, 4933 / 2000000, 32887 / 10000000, 877 / 200000, 58467 / 10000000, 19489 / 2500000, 51971 / 5000000, 13859 / 1000000, 184787 / 10000000, 246383 / 10000000],
        B' := 21218 / 25,
        cert := { m := 1697, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (79 / 25) { m := 1727, r := 0, t := 1 } 864 0 0 1),
        ((1, 18), .dmax { m := 1702, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1702, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_P_m5_i0_r4_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid5_twenty_W_P (some B_mid4_twenty_W_P) caps_20_w10_1 chain_20_P_m5_i0_r4 = true := by
  decide +kernel

def chain_20_P_m5_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 171200000 / 21691,
  Dcell := 3210,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000],
    B' := 100657 / 100,
    cert := { m := 2013, r := 7 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 33712000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 17 / 2000, 33 / 2000, 1 / 40, 61 / 2000, 79 / 2000, 9 / 200, 109 / 2000, 67 / 1000, 67 / 1000, 161 / 2000, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 7781 / 100000000, 18847 / 100000000, 52899 / 100000000, 70533 / 100000000, 23511 / 25000000, 7837 / 6250000, 16719 / 10000000, 5573 / 2500000, 297227 / 100000000, 396303 / 100000000, 105681 / 20000000, 704541 / 100000000, 939389 / 100000000],
        B' := 24374 / 25,
        cert := { m := 1949, r := 23 / 25, t := 6 }
      },
      closures := [
        ((3, 16), .pdd (54 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 17), .pdd (123 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (17) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .pdd (20) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 16), .pdd (116 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 12), .pdd (134 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 13), .pdd (311 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 14), .pdd (186 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 15), .pdd (219 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 11), .pdd (301 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 12), .pdd (358 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 13), .pdd (416 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 14), .pdd (993 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 9), .pdd (803 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 10), .pdd (102) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 11), .pdd (125) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 12), .pdd (148) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 13), .pdd (172) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 8), .pdd (153) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 9), .pdd (204) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 10), .pdd (258) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 11), .pdd (316) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 12), .pdd (375) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 8), .pdd (299) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 9), .pdd (397) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 10), .pdd (503) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 11), .pdd (615) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 7), .pdd (351) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 8), .pdd (493) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 9), .pdd (654) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 10), .pdd (830) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 7), .pdd (1130) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 8), .pdd (1590) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 9), .pdd (2110) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 6), .pdd (1130) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 7), .pdd (1710) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 8), .pdd (2400) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 6), .pdd (2890) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 7), .pdd (4370) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    },
    {
      lamPrev := 1429400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 13 / 1000, 41 / 2000, 61 / 2000, 77 / 2000, 6 / 125, 109 / 2000, 67 / 1000, 29 / 400, 21 / 250, 21 / 250, 41 / 400, 43 / 400],
        ds := [2267 / 100000000, 7781 / 100000000, 50289 / 100000000, 16763 / 25000000, 89403 / 100000000, 23841 / 20000000, 7947 / 5000000, 2649 / 1250000, 282561 / 100000000, 376749 / 100000000, 125583 / 25000000, 41861 / 6250000, 178607 / 20000000, 595357 / 50000000],
        B' := 93907 / 100,
        cert := { m := 1878, r := 7 / 50, t := 2 }
      },
      closures := [
        ((3, 15), .pdd (62 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 16), .pdd (137 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 13), .pdd (123 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (138 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .pdd (309 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((5, 11), .pdd (87 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 12), .pdd (238 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 13), .pdd (103 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 14), .pdd (289 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((6, 9), .pdd (407 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 10), .pdd (913 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 11), .pdd (101) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 12), .pdd (110) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 13), .pdd (119) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 14), .pdd (134) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 8), .pdd (150) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 9), .pdd (170) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 10), .pdd (191) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 11), .pdd (211) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 12), .pdd (231) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 13), .pdd (250) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 8), .pdd (358) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 9), .pdd (407) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 10), .pdd (456) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 11), .pdd (504) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 12), .pdd (552) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 7), .pdd (539) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 8), .pdd (622) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 9), .pdd (708) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 10), .pdd (793) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 11), .pdd (877) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 6), .pdd (1110) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 7), .pdd (1290) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 8), .pdd (1490) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 9), .pdd (1700) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 10), .pdd (1900) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 6), .pdd (1970) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 7), .pdd (2300) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 8), .pdd (2650) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 9), .pdd (3010) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 6), .pdd (5960) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 7), .pdd (6930) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 8), .pdd (8000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 5), .pdd (6490) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 6), .pdd (7390) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 7), .pdd (8590) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 5), .pdd (14900) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 6), .pdd (16900) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    },
    {
      lamPrev := 39475000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 7 / 400, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 27 / 250, 267 / 2000],
        ds := [2267 / 100000000, 2023 / 10000000, 34121 / 50000000, 9099 / 10000000, 3033 / 2500000, 1011 / 625000, 337 / 156250, 143787 / 50000000, 383433 / 100000000, 102249 / 20000000, 34083 / 5000000, 11361 / 1250000, 1211841 / 100000000, 2463053 / 100000000],
        B' := 44433 / 50,
        cert := { m := 1777, r := 8 / 25, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (21 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 18), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 13), .pdd (19) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 14), .pdd (199 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 15), .pdd (21) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 16), .pdd (221 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 11), .pdd (391 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 12), .pdd (389 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 13), .pdd (194 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (407 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .pdd (429 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((5, 10), .pdd (197 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 11), .pdd (486 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 12), .pdd (483 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 13), .pdd (193 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 14), .pdd (101) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((6, 9), .pdd (240) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 10), .pdd (234) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 11), .pdd (231) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 12), .pdd (229) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 13), .pdd (229) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 14), .pdd (240) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 8), .pdd (565) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 9), .pdd (540) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 10), .pdd (526) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 11), .pdd (519) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 12), .pdd (516) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 13), .pdd (515) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 7), .pdd (1310) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 8), .pdd (1210) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 9), .pdd (1160) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 10), .pdd (1130) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 11), .pdd (1110) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 12), .pdd (1110) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 6), .pdd (3100) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 7), .pdd (2670) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 8), .pdd (2460) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 9), .pdd (2350) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 10), .pdd (2300) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 11), .pdd (2260) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 6), .pdd (5990) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 7), .pdd (5160) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 8), .pdd (4760) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 9), .pdd (4550) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 10), .pdd (4440) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 5), .pdd (14600) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 6), .pdd (10900) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 7), .pdd (9430) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 8), .pdd (8700) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 9), .pdd (8310) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 5), .pdd (25100) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 6), .pdd (18800) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 7), .pdd (16200) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 8), .pdd (14900) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 4), .pdd (119000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 5), .pdd (63100) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 6), .pdd (47300) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 7), .pdd (40700) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 4), .pdd (120000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 5), .pdd (63500) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 6), .pdd (47600) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    },
    {
      lamPrev := 255470000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125],
        ds := [4899 / 100000000, 59967 / 100000000, 19989 / 25000000, 106609 / 100000000, 71073 / 50000000, 189529 / 100000000, 126353 / 50000000, 168471 / 50000000, 56157 / 12500000, 18719 / 3125000, 399339 / 50000000, 212981 / 20000000, 709937 / 50000000, 946583 / 50000000],
        B' := 8553 / 10,
        cert := { m := 1710, r := 3 / 5, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1702, r := 0, t := 1 }),
        ((2, 14), .pdd (99 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 15), .pdd (96 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 16), .pdd (187 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 12), .pdd (643 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 13), .pdd (573 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 14), .pdd (109 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 15), .pdd (264 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((13, 4), .pdd (6170000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 5), .pdd (1360000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 6), .pdd (564000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 7), .pdd (320000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 4), .pdd (8990000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 5), .pdd (1980000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((14, 6), .pdd (822000) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    },
    {
      lamPrev := 9082700000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125],
        ds := [2249 / 10000000, 5981 / 10000000, 319 / 400000, 5317 / 5000000, 14179 / 10000000, 9453 / 5000000, 25209 / 10000000, 8403 / 2500000, 44817 / 10000000, 59757 / 10000000, 79677 / 10000000, 26559 / 2500000, 8853 / 625000, 37773 / 2000000],
        B' := 42019 / 50,
        cert := { m := 1680, r := 19 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (233 / 100) { m := 1710, r := 0, t := 1 } 856 0 0 1),
        ((1, 18), .dmax { m := 1702, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1702, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_P_m5_i0_r5_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid5_twenty_W_P (some B_mid4_twenty_W_P) caps_20_w10_1 chain_20_P_m5_i0_r5 = true := by
  decide +kernel

def chain_20_P_m5_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 1951360000 / 10529,
  Dcell := 60980,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000],
    B' := 99417 / 100,
    cert := { m := 1988, r := 17 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 7895400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 21 / 2000, 7 / 400, 1 / 40, 9 / 250, 89 / 2000, 107 / 2000, 11 / 200, 67 / 1000, 71 / 1000, 21 / 250, 21 / 250],
        ds := [2267 / 100000000, 7781 / 100000000, 17023 / 50000000, 55257 / 100000000, 18419 / 25000000, 19647 / 20000000, 130981 / 100000000, 87321 / 50000000, 232857 / 100000000, 310477 / 100000000, 41397 / 10000000, 551961 / 100000000, 735949 / 100000000],
        B' := 94957 / 100,
        cert := { m := 1899, r := 7 / 50, t := 2 }
      },
      closures := [
        ((3, 16), .pdd (117 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 17), .pdd (66 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 13), .pdd (19) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (223 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .pdd (257 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((5, 12), .pdd (189 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 13), .pdd (226 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 14), .pdd (53) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((6, 10), .pdd (252 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 11), .pdd (298 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 12), .pdd (713 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 13), .pdd (853 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 14), .pdd (999 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 9), .pdd (453 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 10), .pdd (110) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 11), .pdd (130) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 12), .pdd (156) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 13), .pdd (186) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 8), .pdd (150) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 9), .pdd (189) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 10), .pdd (230) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 11), .pdd (272) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 12), .pdd (326) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 7), .pdd (351) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 8), .pdd (462) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 9), .pdd (582) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 10), .pdd (708) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 11), .pdd (837) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 7), .pdd (596) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 8), .pdd (784) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 9), .pdd (988) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 10), .pdd (1200) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 6), .pdd (1110) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 7), .pdd (1530) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 8), .pdd (2020) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 9), .pdd (2540) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 6), .pdd (1750) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 7), .pdd (2430) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 8), .pdd (3190) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 6), .pdd (5370) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 7), .pdd (7430) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    },
    {
      lamPrev := 91297000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 7 / 1000, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 23 / 250, 421 / 4000, 43 / 400],
        ds := [2267 / 100000000, 1733 / 10000000, 1353 / 2000000, 90201 / 100000000, 120269 / 100000000, 160359 / 100000000, 213813 / 100000000, 71271 / 25000000, 380113 / 100000000, 253409 / 50000000, 337879 / 50000000, 901011 / 100000000, 1201349 / 100000000],
        B' := 88569 / 100,
        cert := { m := 1771, r := 19 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (459 / 50) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 18), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 14), .pdd (17) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 15), .pdd (91 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 16), .pdd (97 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 12), .pdd (177 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 13), .pdd (192 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (206 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .pdd (441 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((5, 10), .pdd (641 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 11), .pdd (657 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 12), .pdd (699 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 13), .pdd (378 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 14), .pdd (813 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((6, 9), .pdd (149) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 10), .pdd (152) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 11), .pdd (156) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 12), .pdd (166) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 13), .pdd (179) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 14), .pdd (193) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 8), .pdd (330) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 9), .pdd (334) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 10), .pdd (342) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 11), .pdd (351) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 12), .pdd (373) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 13), .pdd (404) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 7), .pdd (711) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 8), .pdd (708) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 9), .pdd (718) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 10), .pdd (734) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 11), .pdd (753) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 12), .pdd (801) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 6), .pdd (1510) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 7), .pdd (1440) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 8), .pdd (1440) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 9), .pdd (1460) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 10), .pdd (1490) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 11), .pdd (1530) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 6), .pdd (2920) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 7), .pdd (2790) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 8), .pdd (2780) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 9), .pdd (2820) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 10), .pdd (2890) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 5), .pdd (6370) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 6), .pdd (5510) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 7), .pdd (5260) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 8), .pdd (5240) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 9), .pdd (5320) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 5), .pdd (10600) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 6), .pdd (9160) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 7), .pdd (8750) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 8), .pdd (8710) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 5), .pdd (27300) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 6), .pdd (23600) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 7), .pdd (22500) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    },
    {
      lamPrev := 153550000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000],
        ds := [639 / 10000000, 6219 / 10000000, 8293 / 10000000, 5529 / 5000000, 2949 / 2000000, 983 / 500000, 13107 / 5000000, 4369 / 1250000, 46603 / 10000000, 31069 / 5000000, 82851 / 10000000, 110469 / 10000000, 147293 / 10000000],
        B' := 42007 / 50,
        cert := { m := 1680, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .pdd (813 / 100) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((1, 19), .dmax { m := 1702, r := 0, t := 1 }),
        ((2, 14), .pdd (223 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 15), .pdd (107 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 16), .pdd (104 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 12), .pdd (689 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 13), .pdd (323 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 14), .pdd (307 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 11), .pdd (202) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 12), .pdd (181) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 13), .pdd (170) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (161) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((11, 5), .pdd (540000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 6), .pdd (222000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 7), .pdd (124000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 8), .pdd (83100) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 9), .pdd (61800) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 4), .pdd (6840000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 5), .pdd (1470000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 6), .pdd (604000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((13, 7), .pdd (339000) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m5_i0_r6_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid5_twenty_W_P (some B_mid4_twenty_W_P) caps_20_w10_1 chain_20_P_m5_i0_r6 = true := by
  decide +kernel

def chain_20_P_m5_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 4634468000 / 1061,
  Dcell := 1158617,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000],
    B' := 48863 / 50,
    cert := { m := 1954, r := 13 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1174000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 13 / 1000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 21 / 250],
        ds := [2267 / 100000000, 7781 / 100000000, 11187 / 20000000, 3729 / 5000000, 99441 / 100000000, 33147 / 25000000, 11049 / 6250000, 3683 / 1562500, 314283 / 100000000, 104761 / 25000000, 279363 / 50000000, 93121 / 12500000],
        B' := 9001 / 10,
        cert := { m := 1800, r := 1 / 5, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (64 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 16), .pdd (141 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 13), .pdd (126 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (57 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .pdd (159 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((5, 11), .pdd (197 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 12), .pdd (461 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 13), .pdd (264 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 14), .pdd (597 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((6, 10), .pdd (831 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 11), .pdd (497 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 12), .pdd (116) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 13), .pdd (133) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 14), .pdd (151) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 9), .pdd (163) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 10), .pdd (193) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 11), .pdd (230) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 12), .pdd (269) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 13), .pdd (309) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 8), .pdd (277) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 9), .pdd (324) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 10), .pdd (382) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 11), .pdd (457) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 12), .pdd (534) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 7), .pdd (402) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 8), .pdd (481) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 9), .pdd (563) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 10), .pdd (665) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 11), .pdd (795) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 7), .pdd (1270) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 8), .pdd (1520) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 9), .pdd (1780) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 10), .pdd (2100) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 6), .pdd (1400) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 7), .pdd (1710) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 8), .pdd (2050) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 9), .pdd (2400) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 6), .pdd (4240) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 7), .pdd (5170) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 8), .pdd (6190) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    },
    {
      lamPrev := 522800000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000],
        ds := [4899 / 100000000, 16263 / 25000000, 86737 / 100000000, 2313 / 2000000, 154201 / 100000000, 102801 / 50000000, 34267 / 12500000, 73103 / 20000000, 243677 / 50000000, 324903 / 50000000, 108301 / 12500000, 1155211 / 100000000],
        B' := 82729 / 100,
        cert := { m := 1654, r := 29 / 50, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1702, r := 0, t := 1 }),
        ((2, 14), .pdd (163 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 15), .pdd (16) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 16), .pdd (79 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 12), .pdd (477 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 13), .pdd (46) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 14), .pdd (224 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 15), .pdd (44) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 11), .pdd (132) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 12), .pdd (125) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 13), .pdd (121) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (118) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((5, 10), .pdd (350) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 11), .pdd (327) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 12), .pdd (312) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 13), .pdd (301) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 14), .pdd (293) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((6, 9), .pdd (950) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 10), .pdd (830) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 11), .pdd (777) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 12), .pdd (740) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 13), .pdd (714) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 14), .pdd (695) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 8), .pdd (2660) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 9), .pdd (2140) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 10), .pdd (1870) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 11), .pdd (1750) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 12), .pdd (1660) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 13), .pdd (1610) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 7), .pdd (7720) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 8), .pdd (5710) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 9), .pdd (4590) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 10), .pdd (4010) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 11), .pdd (3750) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 12), .pdd (3570) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 6), .pdd (24500) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 7), .pdd (15700) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 8), .pdd (11600) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 9), .pdd (9330) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 10), .pdd (8160) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 11), .pdd (7630) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 6), .pdd (47300) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 7), .pdd (30300) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 8), .pdd (22400) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 9), .pdd (18000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 10), .pdd (15800) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 5), .pdd (174000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 6), .pdd (86300) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 7), .pdd (55400) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 8), .pdd (41000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 9), .pdd (32900) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 5), .pdd (299000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 6), .pdd (148000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 7), .pdd (95000) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((12, 8), .pdd (70300) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m5_i0_r7_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid5_twenty_W_P (some B_mid4_twenty_W_P) caps_20_w10_1 chain_20_P_m5_i0_r7 = true := by
  decide +kernel

def chain_20_P_m5_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 234812928000 / 2273,
  Dcell := 22013712,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000],
    B' := 95621 / 100,
    cert := { m := 1912, r := 21 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 114860000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 13 / 2000, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 67 / 1000, 163 / 2000, 21 / 250],
        ds := [2267 / 100000000, 1463 / 10000000, 18977 / 25000000, 101211 / 100000000, 134949 / 100000000, 44983 / 25000000, 23991 / 10000000, 7997 / 2500000, 426507 / 100000000, 568677 / 100000000, 189559 / 25000000],
        B' := 42447 / 50,
        cert := { m := 1697, r := 22 / 25, t := 6 }
      },
      closures := [
        ((2, 17), .pdd (909 / 100) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 18), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 14), .pdd (79 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 15), .pdd (17) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 16), .pdd (91 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 12), .pdd (65 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 13), .pdd (177 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (383 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .pdd (411 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((5, 10), .pdd (262 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 11), .pdd (291 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 12), .pdd (64) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 13), .pdd (349 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 14), .pdd (151 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((6, 9), .pdd (110) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 10), .pdd (124) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 11), .pdd (138) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 12), .pdd (152) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 13), .pdd (166) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 14), .pdd (179) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 8), .pdd (218) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 9), .pdd (248) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 10), .pdd (280) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 11), .pdd (311) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 12), .pdd (342) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 13), .pdd (373) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 7), .pdd (428) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 8), .pdd (467) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 9), .pdd (533) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 10), .pdd (600) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 11), .pdd (667) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 12), .pdd (734) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 7), .pdd (1060) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 8), .pdd (1150) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 9), .pdd (1320) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 10), .pdd (1480) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 11), .pdd (1650) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 6), .pdd (1620) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 7), .pdd (1680) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 8), .pdd (1840) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 9), .pdd (2100) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 10), .pdd (2360) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 6), .pdd (4330) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 7), .pdd (4500) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 8), .pdd (4910) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((11, 9), .pdd (5610) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m5_i0_r8_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid5_twenty_W_P (some B_mid4_twenty_W_P) caps_20_w10_1 chain_20_P_m5_i0_r8 = true := by
  decide +kernel

def chain_20_P_m5_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 4780120240000 / 1949,
  Dcell := 418260521,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000],
    B' := 93127 / 100,
    cert := { m := 1862, r := 27 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 7591100000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000],
        ds := [2267 / 100000000, 10457 / 25000000, 96881 / 100000000, 5167 / 4000000, 86117 / 50000000, 114823 / 50000000, 61239 / 20000000, 20413 / 5000000, 544347 / 100000000, 181449 / 25000000],
        B' := 80177 / 100,
        cert := { m := 1603, r := 27 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (11) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 17), .pdd (113 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 18), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 13), .pdd (24) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 14), .pdd (123 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 15), .pdd (253 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 16), .pdd (26) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 11), .pdd (55) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 12), .pdd (563 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 13), .pdd (289 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (593 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((5, 10), .pdd (134) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 11), .pdd (137) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 12), .pdd (140) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 13), .pdd (144) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 14), .pdd (148) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((6, 9), .pdd (313) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 10), .pdd (318) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 11), .pdd (324) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 12), .pdd (332) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 13), .pdd (341) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 14), .pdd (350) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 8), .pdd (704) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 9), .pdd (705) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 10), .pdd (715) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 11), .pdd (730) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 12), .pdd (748) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 13), .pdd (767) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 7), .pdd (1540) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 8), .pdd (1510) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 9), .pdd (1510) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 10), .pdd (1540) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 11), .pdd (1570) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 12), .pdd (1600) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 6), .pdd (3370) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 7), .pdd (3140) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 8), .pdd (3070) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 9), .pdd (3080) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 10), .pdd (3120) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 11), .pdd (3190) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 6), .pdd (6520) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 7), .pdd (6070) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 8), .pdd (5940) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 9), .pdd (5950) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((10, 10), .pdd (6030) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m5_i0_r9_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid5_twenty_W_P (some B_mid4_twenty_W_P) caps_20_w10_1 chain_20_P_m5_i0_r9 = true := by
  decide +kernel

def chain_20_P_m5_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 1271511983520000 / 3361,
  Dcell := 7946949897,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000],
    B' := 92131 / 100,
    cert := { m := 1842, r := 31 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 345270000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800],
        ds := [4899 / 100000000, 9389 / 12500000, 2003 / 2000000, 66767 / 50000000, 89023 / 50000000, 47479 / 20000000, 316527 / 100000000, 105509 / 25000000, 112543 / 20000000],
        B' := 39351 / 50,
        cert := { m := 1574, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 19), .dmax { m := 1702, r := 0, t := 1 }),
        ((2, 14), .pdd (88 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 15), .pdd (86 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 16), .pdd (169 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 12), .pdd (261 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 13), .pdd (50) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 14), .pdd (97 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 15), .pdd (473 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 11), .pdd (145) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 12), .pdd (137) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 13), .pdd (132) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (127) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((5, 10), .pdd (390) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 11), .pdd (362) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 12), .pdd (341) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 13), .pdd (327) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 14), .pdd (317) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((6, 9), .pdd (1030) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 10), .pdd (926) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 11), .pdd (858) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 12), .pdd (810) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 13), .pdd (776) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 14), .pdd (751) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 8), .pdd (2680) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 9), .pdd (2310) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 10), .pdd (2080) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 11), .pdd (1930) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 12), .pdd (1820) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 13), .pdd (1750) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 7), .pdd (7120) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 8), .pdd (5750) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 9), .pdd (4970) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 10), .pdd (4470) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 11), .pdd (4140) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 12), .pdd (3910) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 6), .pdd (20100) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 7), .pdd (14500) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 8), .pdd (11700) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 9), .pdd (10100) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 10), .pdd (9090) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((9, 11), .pdd (8420) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m5_i0_r10_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid5_twenty_W_P (some B_mid4_twenty_W_P) caps_20_w10_1 chain_20_P_m5_i0_r10 = true := by
  decide +kernel

def chain_20_P_m5_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 9319220711857520000 / 1137,
  Dcell := 116490258898219,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000],
    B' := 47859 / 50,
    cert := { m := 1914, r := 9 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 8436600000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000],
        ds := [2267 / 100000000, 10457 / 25000000, 53441 / 50000000, 14251 / 10000000, 95007 / 50000000, 253353 / 100000000, 84451 / 25000000, 225203 / 50000000],
        B' := 84471 / 100,
        cert := { m := 1689, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (53 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 17), .pdd (109 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((2, 18), .dmax { m := 1702, r := 0, t := 1 }),
        ((3, 13), .pdd (229 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 14), .pdd (47 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 15), .pdd (243 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 16), .pdd (25) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((3, 17), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 11), .pdd (52) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 12), .pdd (107 / 2) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 13), .pdd (551 / 10) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 14), .pdd (284 / 5) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((4, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1702, r := 0, t := 1 }),
        ((5, 10), .pdd (126) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 11), .pdd (129) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 12), .pdd (133) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 13), .pdd (137) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 14), .pdd (141) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((5, 15), .dmax { m := 1702, r := 0, t := 1 }),
        ((6, 9), .pdd (293) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 10), .pdd (299) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 11), .pdd (307) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 12), .pdd (316) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 13), .pdd (325) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((6, 14), .pdd (335) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 8), .pdd (652) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 9), .pdd (659) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 10), .pdd (673) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 11), .pdd (690) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 12), .pdd (710) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((7, 13), .pdd (732) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 7), .pdd (1420) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 8), .pdd (1400) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 9), .pdd (1410) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 10), .pdd (1440) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 11), .pdd (1480) { m := 1764, r := 0, t := 1 } 882 0 0 1),
        ((8, 12), .pdd (1520) { m := 1764, r := 0, t := 1 } 882 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_m5_i0_r11_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_mid5_twenty_W_P (some B_mid4_twenty_W_P) caps_20_w10_1 chain_20_P_m5_i0_r11 = true := by
  decide +kernel

private def Wlo_20_P_m5 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_20_P_m5 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 10

private def capsOf_20_P_m5 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_20_w10_1

private def chainOf_20_P_m5 (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_20_P_m5_i0_r4
  | _, 1 => chain_20_P_m5_i0_r5
  | _, 2 => chain_20_P_m5_i0_r6
  | _, 3 => chain_20_P_m5_i0_r7
  | _, 4 => chain_20_P_m5_i0_r8
  | _, 5 => chain_20_P_m5_i0_r9
  | _, 6 => chain_20_P_m5_i0_r10
  | _, _ => chain_20_P_m5_i0_r11

private def ivList_20_P_m5 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_twenty_W_P_m5
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_twenty_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 20 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid5_twenty_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_twenty_W_P primes_twenty_W_P
    851 16 55 1000 modulus_twenty_W_P primes_twenty_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_twenty_W_P.toFinset, q) = NQ_twenty_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_twenty_W_P_eq.symm)
  have hdvd : 232792560 * NQ_twenty_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_20_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 20) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_twenty_W_P) (Q := primes_twenty_W_P.toFinset) (facs := facsBase20)
    (tab := GcdShiftGen.dmaxTable 20) (Mn := StagedCells.sharpM_20)
    (B_mid := B_mid5_twenty_W_P) (B_prior := (some B_mid4_twenty_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_20_ok hdvd GcdShiftGen.checkDmaxTable_20_ok sharpM_20_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_twenty_W_P_m4 hprev hprime_divs v hv hprim)
    ivList_20_P_m5 Wlo_20_P_m5 Whi_20_P_m5 capsOf_20_P_m5 (fun _ => Fin 8) chainOf_20_P_m5
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_20_P_m5], by norm_num [Wlo_20_P_m5]; linarith, by norm_num [Whi_20_P_m5]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 20 := by
      have h := LonelyRunner.rieszDelta_twenty_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 20) (r_hi := 11) (by omega) hδ
      scCap20 116490258898219 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap20 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap20 r a ≤ (chainOf_20_P_m5 iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap20 4 a ≤ 169 := scCap20_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 5 a ≤ 3210 := scCap20_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 6 a ≤ 60980 := scCap20_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 7 a ≤ 1158617 := scCap20_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 8 a ≤ 22013712 := scCap20_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 9 a ≤ 418260521 := scCap20_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 10 a ≤ 7946949897 := scCap20_P_rowCap_10 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 11 a ≤ 116490258898219 := scCap20_P_rowCap_11 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_20_P_m5 iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 20) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_20_P_m5 iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_20_P_m5 iv ⟨7, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨7, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_20_P_m5 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_20_P_m5_i0_r4 from rfl]; dsimp only [chain_20_P_m5_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (802) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m5 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_20_P_m5_i0_r5 from rfl]; dsimp only [chain_20_P_m5_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (65073 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m5 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_20_P_m5_i0_r6 from rfl]; dsimp only [chain_20_P_m5_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (10529 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m5 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_20_P_m5_i0_r7 from rfl]; dsimp only [chain_20_P_m5_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2122 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m5 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_20_P_m5_i0_r8 from rfl]; dsimp only [chain_20_P_m5_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (6819 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m5 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_20_P_m5_i0_r9 from rfl]; dsimp only [chain_20_P_m5_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (13643 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m5 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_20_P_m5_i0_r10 from rfl]; dsimp only [chain_20_P_m5_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (3361 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P_m5 ⟨0, hiv⟩ ⟨7, hck⟩ = chain_20_P_m5_i0_r11 from rfl]; dsimp only [chain_20_P_m5_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (1137 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_20_w10_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_20_P_m5, caps_20_w10_1] using hRle) (by simpa [capsOf_20_P_m5, caps_20_w10_1] using hcap_ne) s hs
      simpa [Whi_20_P_m5] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_20_P_m5_i0_r4_ok
      · exact chain_20_P_m5_i0_r5_ok
      · exact chain_20_P_m5_i0_r6_ok
      · exact chain_20_P_m5_i0_r7_ok
      · exact chain_20_P_m5_i0_r8_ok
      · exact chain_20_P_m5_i0_r9_ok
      · exact chain_20_P_m5_i0_r10_ok
      · exact chain_20_P_m5_i0_r11_ok

def chain_20_P_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 135200 / 401,
  Dcell := 169,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21, 5 / 42],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000, 510153 / 25000000],
    B' := 20279 / 20,
    cert := { m := 2027, r := 9 / 10, t := 6 }
  },
  steps := [
    {
      lamPrev := 86975000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 1 / 126, 33 / 2000, 1 / 40, 61 / 2000, 77 / 2000, 89 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 163 / 2000, 21 / 250, 2 / 21, 5 / 42],
        ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 52953 / 100000000, 14121 / 20000000, 4707 / 5000000, 125521 / 100000000, 83681 / 50000000, 4463 / 2000000, 148767 / 50000000, 49589 / 12500000, 10579 / 2000000, 705267 / 100000000, 235089 / 25000000, 510153 / 25000000],
        B' := 49221 / 50,
        cert := { m := 1968, r := 21 / 25, t := 6 }
      },
      closures := [
        ((4, 14), .pdd (69 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .pdd (93 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 16), .pdd (63 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 12), .pdd (37 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 13), .pdd (217 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 14), .pdd (151 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 15), .pdd (407 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 11), .pdd (251 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 12), .pdd (79 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 13), .pdd (29 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 14), .pdd (807 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 9), .pdd (83 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 10), .pdd (321 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 11), .pdd (138 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 12), .pdd (869 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 13), .pdd (64 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 9), .pdd (102 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 10), .pdd (789 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 11), .pdd (68 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 12), .pdd (213 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 8), .pdd (17 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 9), .pdd (771 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 10), .pdd (149 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 11), .pdd (128 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 7), .pdd (49 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 8), .pdd (28 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 9), .pdd (127 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 10), .pdd (123 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 7), .pdd (631 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 8), .pdd (18) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 9), .pdd (409 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 6), .pdd (113 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 7), .pdd (453 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 8), .pdd (259 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 6), .pdd (609 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 7), .pdd (49 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    },
    {
      lamPrev := 4538300000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 21 / 2000, 41 / 2000, 61 / 2000, 37 / 1000, 9 / 200, 109 / 2000, 67 / 1000, 141 / 2000, 21 / 250, 21 / 250, 103 / 1000, 43 / 400, 5 / 42],
        ds := [2267 / 100000000, 7781 / 100000000, 17023 / 50000000, 30663 / 50000000, 81769 / 100000000, 54513 / 50000000, 145369 / 100000000, 96913 / 50000000, 51687 / 20000000, 17229 / 5000000, 459441 / 100000000, 612589 / 100000000, 408393 / 50000000, 136131 / 12500000, 45377 / 3125000],
        B' := 38543 / 40,
        cert := { m := 1927, r := 3 / 20, t := 4 }
      },
      closures := [
        ((3, 16), .pdd (89 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 17), .dmax { m := 1700, r := 1 / 5, t := 2 }),
        ((4, 13), .pdd (81 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .pdd (213 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .pdd (137 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 16), .pdd (71 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 11), .pdd (17 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 12), .pdd (247 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 13), .pdd (339 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 14), .pdd (223 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 15), .pdd (573 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 10), .pdd (273 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 11), .pdd (107 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 12), .pdd (311 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 13), .pdd (214 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 14), .pdd (113 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 8), .pdd (91 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 9), .pdd (179 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 10), .pdd (154 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 11), .pdd (193 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 12), .pdd (14) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 13), .pdd (193 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 8), .pdd (371 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 9), .pdd (729 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 10), .pdd (63 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 11), .pdd (197 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 12), .pdd (143 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 7), .pdd (68 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 8), .pdd (129 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 9), .pdd (127 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 10), .pdd (219 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 11), .pdd (171 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 6), .pdd (229 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 7), .pdd (719 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 8), .pdd (171 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 9), .pdd (168 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 10), .pdd (289 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 6), .pdd (92 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 7), .pdd (58 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 8), .pdd (55 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 9), .pdd (54) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 6), .pdd (111 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 7), .pdd (349 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 8), .pdd (83) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 5), .pdd (69 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 6), .pdd (27 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 7), .pdd (423 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((14, 5), .pdd (323 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((14, 6), .pdd (158 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    },
    {
      lamPrev := 564300000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 27 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 7 / 80, 421 / 4000, 43 / 400, 43 / 400, 131 / 1000],
        ds := [2267 / 100000000, 9831 / 100000000, 25133 / 50000000, 33511 / 50000000, 89363 / 100000000, 119151 / 100000000, 158869 / 100000000, 105913 / 50000000, 56487 / 20000000, 376581 / 100000000, 125527 / 25000000, 334739 / 50000000, 446319 / 50000000, 238037 / 20000000, 89667 / 4000000],
        B' := 37729 / 40,
        cert := { m := 1886, r := 9 / 20, t := 6 }
      },
      closures := [
        ((2, 18), .pdd (137 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 14), .pdd (139 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 15), .pdd (43 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 16), .pdd (54 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 12), .pdd (41 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 13), .pdd (43 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .pdd (68 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .pdd (337 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((5, 10), .pdd (8 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 11), .pdd (47 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 12), .pdd (323 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 13), .pdd (106 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 14), .pdd (134 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((6, 9), .pdd (239 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 10), .pdd (381 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 11), .pdd (557 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 12), .pdd (767 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 13), .pdd (101 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 14), .pdd (127 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 8), .pdd (303 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 9), .pdd (539 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 10), .pdd (214 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 11), .pdd (25 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 12), .pdd (173 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 13), .pdd (227 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 7), .pdd (78 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 8), .pdd (651 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 9), .pdd (58 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 10), .pdd (92 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 11), .pdd (269 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 12), .pdd (37) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 6), .pdd (12 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 7), .pdd (127 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 8), .pdd (66 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 9), .pdd (47 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 10), .pdd (187 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 11), .pdd (547 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 6), .pdd (93 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 7), .pdd (123 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 8), .pdd (128 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 9), .pdd (91 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 10), .pdd (361 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 5), .pdd (277 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 6), .pdd (53 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 7), .pdd (28) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 8), .pdd (292 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 9), .pdd (104) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 5), .pdd (379 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 6), .pdd (73 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 7), .pdd (192 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 8), .pdd (801 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 5), .pdd (244 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 6), .pdd (187 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 7), .pdd (989 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((15, 4), .pdd (39 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((15, 5), .pdd (142 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    },
    {
      lamPrev := 73774000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 9 / 500, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125, 143 / 1000],
        ds := [2267 / 100000000, 2023 / 10000000, 66161 / 100000000, 17643 / 20000000, 5881 / 5000000, 156827 / 100000000, 209103 / 100000000, 55761 / 20000000, 371741 / 100000000, 99131 / 20000000, 330437 / 50000000, 440583 / 50000000, 1174889 / 100000000, 1566519 / 100000000, 522173 / 25000000],
        B' := 3615 / 4,
        cert := { m := 1807, r := 1 / 2, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (139 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 18), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 13), .pdd (7 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 14), .pdd (17 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 15), .pdd (51 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 16), .pdd (249 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 11), .pdd (9 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 12), .pdd (47 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 13), .pdd (59 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .pdd (359 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .pdd (43 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((11, 5), .pdd (919 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 6), .pdd (139 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 7), .pdd (62) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 8), .pdd (114) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 9), .pdd (183) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 4), .pdd (491 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 5), .pdd (251 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 6), .pdd (379 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 7), .pdd (169) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((14, 4), .pdd (143 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((14, 5), .pdd (73 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((14, 6), .pdd (110) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((15, 4), .pdd (73 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((15, 5), .pdd (149 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    },
    {
      lamPrev := 1423500000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 400, 7 / 500, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125, 623 / 4000],
        ds := [2499 / 100000000, 58653 / 100000000, 15641 / 20000000, 52137 / 50000000, 139033 / 100000000, 92689 / 50000000, 247171 / 100000000, 164781 / 50000000, 54927 / 12500000, 18309 / 3125000, 6103 / 781250, 1041579 / 100000000, 347193 / 25000000, 115731 / 6250000, 2468929 / 100000000],
        B' := 174077 / 200,
        cert := { m := 1740, r := 77 / 100, t := 6 }
      },
      closures := [
        ((1, 19), .dmax { m := 1700, r := 0, t := 1 }),
        ((2, 14), .pdd (69 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 15), .pdd (77 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 16), .pdd (89 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 17), .pdd (101 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 18), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 12), .pdd (283 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 13), .pdd (13 / 4) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 14), .pdd (183 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 15), .pdd (411 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((15, 3), .pdd (537 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((15, 4), .pdd (295) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((15, 5), .pdd (755) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    },
    {
      lamPrev := 50637000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125, 623 / 4000],
        ds := [1959 / 10000000, 2927 / 5000000, 3903 / 5000000, 1301 / 1250000, 6939 / 5000000, 2313 / 1250000, 771 / 312500, 32897 / 10000000, 43863 / 10000000, 14621 / 2500000, 77979 / 10000000, 103973 / 10000000, 138631 / 10000000, 92421 / 5000000, 246457 / 10000000],
        B' := 17001 / 20,
        cert := { m := 1700, r := 1 / 10, t := 2 }
      },
      closures := [
        ((1, 17), .pdd (13 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((1, 18), .pdd (141 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((1, 19), .dmax { m := 1700, r := 0, t := 1 }),
        ((2, 14), .pdd (153 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 15), .pdd (81 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 16), .pdd (89 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1700, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_P_i0_r4_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_tgt_twenty_W_P (some B_mid5_twenty_W_P) caps_20_w10_1 chain_20_P_i0_r4 = true := by
  decide +kernel

def chain_20_P_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 171200000 / 21691,
  Dcell := 3210,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000],
    B' := 201313 / 200,
    cert := { m := 2013, r := 13 / 100, t := 2 }
  },
  steps := [
    {
      lamPrev := 33712000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 9 / 1000, 33 / 2000, 1 / 40, 4 / 125, 21 / 500, 97 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 7781 / 100000000, 22347 / 100000000, 3303 / 6250000, 1101 / 1562500, 93953 / 100000000, 125271 / 100000000, 41757 / 25000000, 13919 / 6250000, 296939 / 100000000, 395919 / 100000000, 131973 / 25000000, 703857 / 100000000, 234619 / 25000000],
        B' := 24334 / 25,
        cert := { m := 1946, r := 18 / 25, t := 6 }
      },
      closures := [
        ((3, 16), .pdd (67 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 17), .pdd (87 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .pdd (83 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .pdd (23 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 16), .pdd (77 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 12), .pdd (87 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 13), .pdd (63 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 14), .pdd (363 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 15), .pdd (126 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 10), .pdd (8 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 11), .pdd (271 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 12), .pdd (21 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 13), .pdd (609 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 14), .pdd (439 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 9), .pdd (167 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 10), .pdd (79 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 11), .pdd (533 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 12), .pdd (413 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 13), .pdd (12) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 8), .pdd (9 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 9), .pdd (199 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 10), .pdd (753 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 11), .pdd (127 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 12), .pdd (197 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 8), .pdd (433 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 9), .pdd (957 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 10), .pdd (181 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 11), .pdd (153 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 7), .pdd (259 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 8), .pdd (357 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 9), .pdd (79 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 10), .pdd (299 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 7), .pdd (417 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 8), .pdd (23) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 9), .pdd (254 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 6), .pdd (11 / 4) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 7), .pdd (21 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 8), .pdd (291 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 6), .pdd (421 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 7), .pdd (323 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    },
    {
      lamPrev := 1218500000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 13 / 1000, 43 / 2000, 61 / 2000, 43 / 1000, 53 / 1000, 59 / 1000, 67 / 1000, 163 / 2000, 21 / 250, 187 / 2000, 43 / 400, 43 / 400],
        ds := [2267 / 100000000, 7781 / 100000000, 50289 / 100000000, 16763 / 25000000, 89403 / 100000000, 23841 / 20000000, 7947 / 5000000, 2649 / 1250000, 282561 / 100000000, 376749 / 100000000, 125583 / 25000000, 41861 / 6250000, 178607 / 20000000, 595357 / 50000000],
        B' := 187813 / 200,
        cert := { m := 1878, r := 13 / 100, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (37 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 16), .pdd (189 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 12), .pdd (1443 / 1000) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 13), .pdd (97 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .pdd (263 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .pdd (69 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((5, 11), .pdd (57 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 12), .pdd (323 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 13), .pdd (87 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 14), .pdd (147 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((6, 9), .pdd (83 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 10), .pdd (69 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 11), .pdd (419 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 12), .pdd (297 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 13), .pdd (8) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 14), .pdd (54 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 8), .pdd (91 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 9), .pdd (343 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 10), .pdd (57 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 11), .pdd (867 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 12), .pdd (123 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 13), .pdd (83 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 7), .pdd (99 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 8), .pdd (89 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 9), .pdd (837 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 10), .pdd (139 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 11), .pdd (211 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 12), .pdd (30) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 7), .pdd (431 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 8), .pdd (483 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 9), .pdd (91 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 10), .pdd (151 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 11), .pdd (459 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 6), .pdd (59 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 7), .pdd (343 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 8), .pdd (77 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 9), .pdd (289 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 10), .pdd (481 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 6), .pdd (631 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 7), .pdd (92 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 8), .pdd (411 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 9), .pdd (387 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 5), .pdd (277 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 6), .pdd (61 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 7), .pdd (177 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 8), .pdd (396 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 5), .pdd (433 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 6), .pdd (19) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 7), .pdd (553 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((14, 5), .pdd (123 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((14, 6), .pdd (271 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    },
    {
      lamPrev := 39475000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 19 / 1000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125],
        ds := [2267 / 100000000, 2023 / 10000000, 80419 / 100000000, 53613 / 50000000, 17871 / 12500000, 5957 / 3125000, 127083 / 50000000, 42361 / 12500000, 451851 / 100000000, 602469 / 100000000, 803293 / 100000000, 535529 / 50000000, 714039 / 50000000, 380821 / 20000000],
        B' := 34927 / 40,
        cert := { m := 1746, r := 7 / 20, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (157 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 18), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 13), .pdd (141 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 14), .pdd (179 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 15), .pdd (221 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 16), .pdd (67 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 11), .pdd (97 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 12), .pdd (63 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 13), .pdd (157 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .pdd (199 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .pdd (493 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((5, 10), .pdd (71 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 11), .pdd (483 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 12), .pdd (627 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 13), .pdd (781 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 14), .pdd (989 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((6, 9), .pdd (289 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 10), .pdd (421 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 11), .pdd (23 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 12), .pdd (149 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 13), .pdd (37 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 14), .pdd (47 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 7), .pdd (971 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 8), .pdd (88 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 9), .pdd (279 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 10), .pdd (407 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 11), .pdd (277 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 12), .pdd (359 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 6), .pdd (903 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 7), .pdd (197 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 8), .pdd (357 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 9), .pdd (284 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 10), .pdd (827 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 11), .pdd (113) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 5), .pdd (54 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 6), .pdd (319 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 7), .pdd (348 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 8), .pdd (126) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 9), .pdd (201) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 5), .pdd (93 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 6), .pdd (547 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 7), .pdd (119) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 8), .pdd (216) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 4), .pdd (301 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 5), .pdd (59 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 6), .pdd (869 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 7), .pdd (190) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((14, 4), .pdd (877 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((14, 5), .pdd (43) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((14, 6), .pdd (127) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    },
    {
      lamPrev := 54294000000000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125],
        ds := [1689 / 10000000, 1197 / 2000000, 7981 / 10000000, 5321 / 5000000, 1419 / 1000000, 18921 / 10000000, 6307 / 2500000, 16819 / 5000000, 44851 / 10000000, 29901 / 5000000, 79737 / 10000000, 106317 / 10000000, 35439 / 2500000, 189009 / 10000000],
        B' := 42157 / 50,
        cert := { m := 1686, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (131 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((1, 18), .pdd (71 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((1, 19), .dmax { m := 1700, r := 0, t := 1 }),
        ((2, 14), .pdd (57 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 15), .pdd (79 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 16), .pdd (87 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 12), .pdd (131 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 13), .pdd (141 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 14), .pdd (393 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1700, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_P_i0_r5_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_tgt_twenty_W_P (some B_mid5_twenty_W_P) caps_20_w10_1 chain_20_P_i0_r5 = true := by
  decide +kernel

def chain_20_P_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 1951360000 / 10529,
  Dcell := 60980,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000],
    B' := 198833 / 200,
    cert := { m := 1988, r := 33 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 7895400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 21 / 2000, 37 / 2000, 51 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 3 / 50, 67 / 1000, 39 / 500, 21 / 250, 21 / 250],
        ds := [2267 / 100000000, 7781 / 100000000, 17023 / 50000000, 55257 / 100000000, 18419 / 25000000, 19647 / 20000000, 130981 / 100000000, 87321 / 50000000, 232857 / 100000000, 310477 / 100000000, 41397 / 10000000, 551961 / 100000000, 735949 / 100000000],
        B' := 94957 / 100,
        cert := { m := 1899, r := 7 / 50, t := 2 }
      },
      closures := [
        ((3, 16), .pdd (39 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 17), .pdd (99 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 13), .pdd (71 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .pdd (101 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .pdd (273 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 16), .pdd (357 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 11), .pdd (38 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 12), .pdd (237 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 13), .pdd (177 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 14), .pdd (5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((6, 10), .pdd (171 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 11), .pdd (14 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 12), .pdd (109 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 13), .pdd (163 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 14), .pdd (461 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 9), .pdd (219 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 10), .pdd (397 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 11), .pdd (162 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 12), .pdd (101 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 13), .pdd (151 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 8), .pdd (207 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 9), .pdd (217 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 10), .pdd (787 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 11), .pdd (129 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 12), .pdd (201 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 7), .pdd (197 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 8), .pdd (509 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 9), .pdd (107 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 10), .pdd (97 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 11), .pdd (317 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 7), .pdd (22 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 8), .pdd (57 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 9), .pdd (239 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 10), .pdd (433 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 6), .pdd (9 / 4) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 7), .pdd (789 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 8), .pdd (102 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 9), .pdd (427 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 6), .pdd (51 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 7), .pdd (179 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 8), .pdd (231 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 6), .pdd (78 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 7), .pdd (549 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    },
    {
      lamPrev := 91297000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 33 / 2000, 53 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400],
        ds := [2267 / 100000000, 2023 / 10000000, 8451 / 12500000, 2817 / 3125000, 120193 / 100000000, 80129 / 50000000, 106839 / 50000000, 56981 / 20000000, 189937 / 50000000, 506499 / 100000000, 675333 / 100000000, 225111 / 25000000, 75037 / 6250000],
        B' := 88421 / 100,
        cert := { m := 1768, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (131 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 18), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 14), .pdd (83 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 15), .pdd (209 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 16), .pdd (257 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 11), .pdd (153 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 12), .pdd (53 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 13), .pdd (143 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .pdd (93 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .pdd (467 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((5, 10), .pdd (231 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 11), .pdd (327 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 12), .pdd (453 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 13), .pdd (153 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 14), .pdd (159 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((6, 9), .pdd (359 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 10), .pdd (547 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 11), .pdd (31 / 4) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 12), .pdd (107 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 13), .pdd (29 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 14), .pdd (189 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 8), .pdd (477 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 9), .pdd (807 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 10), .pdd (123 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 11), .pdd (35 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 12), .pdd (121 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 13), .pdd (327 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 7), .pdd (21 / 4) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 8), .pdd (51 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 9), .pdd (173 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 10), .pdd (132 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 11), .pdd (75 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 12), .pdd (519 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 6), .pdd (441 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 7), .pdd (107 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 8), .pdd (104 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 9), .pdd (176 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 10), .pdd (537 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 11), .pdd (761 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 6), .pdd (213 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 7), .pdd (103 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 8), .pdd (403 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 9), .pdd (681 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 10), .pdd (104) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 5), .pdd (229 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 6), .pdd (78 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 7), .pdd (377 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 8), .pdd (147 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 9), .pdd (124) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 5), .pdd (157 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 6), .pdd (267 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 7), .pdd (323 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 8), .pdd (126) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 5), .pdd (101 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 6), .pdd (343 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 7), .pdd (166) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    },
    {
      lamPrev := 132460000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000],
        ds := [999 / 10000000, 777 / 1250000, 8289 / 10000000, 2763 / 2500000, 921 / 625000, 307 / 156250, 13099 / 5000000, 34931 / 10000000, 1863 / 400000, 621 / 100000, 207 / 25000, 69 / 6250, 147201 / 10000000],
        B' := 167147 / 200,
        cert := { m := 1671, r := 47 / 100, t := 4 }
      },
      closures := [
        ((1, 18), .pdd (13 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((1, 19), .dmax { m := 1700, r := 0, t := 1 }),
        ((2, 14), .pdd (113 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 15), .pdd (51 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 16), .pdd (71 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 12), .pdd (233 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 13), .pdd (136 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 14), .pdd (623 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 11), .pdd (21 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 12), .pdd (123 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 13), .pdd (143 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .pdd (82 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((13, 4), .pdd (625) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 5), .pdd (1210) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 6), .pdd (1920) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((13, 7), .pdd (2700) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_i0_r6_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_tgt_twenty_W_P (some B_mid5_twenty_W_P) caps_20_w10_1 chain_20_P_i0_r6 = true := by
  decide +kernel

def chain_20_P_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 4634468000 / 1061,
  Dcell := 1158617,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000],
    B' := 48863 / 50,
    cert := { m := 1954, r := 13 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1174000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 13 / 1000, 41 / 2000, 61 / 2000, 37 / 1000, 93 / 2000, 109 / 2000, 67 / 1000, 73 / 1000, 21 / 250, 21 / 250],
        ds := [2267 / 100000000, 7781 / 100000000, 11187 / 20000000, 3729 / 5000000, 99441 / 100000000, 33147 / 25000000, 11049 / 6250000, 3683 / 1562500, 314283 / 100000000, 104761 / 25000000, 279363 / 50000000, 93121 / 12500000],
        B' := 180019 / 200,
        cert := { m := 1800, r := 19 / 100, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (147 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 16), .pdd (187 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 13), .pdd (51 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .pdd (279 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .pdd (183 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((5, 11), .pdd (49 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 12), .pdd (299 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 13), .pdd (107 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 14), .pdd (146 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((6, 10), .pdd (299 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 11), .pdd (247 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 12), .pdd (753 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 13), .pdd (54 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 14), .pdd (147 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 8), .pdd (181 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 9), .pdd (177 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 10), .pdd (623 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 11), .pdd (103 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 12), .pdd (157 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 13), .pdd (112 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 8), .pdd (401 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 9), .pdd (391 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 10), .pdd (69 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 11), .pdd (227 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 12), .pdd (173 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 7), .pdd (297 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 8), .pdd (697 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 9), .pdd (68 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 10), .pdd (239 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 11), .pdd (79 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 6), .pdd (9 / 4) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 7), .pdd (139 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 8), .pdd (163 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 9), .pdd (159 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 10), .pdd (561 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 6), .pdd (409 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 7), .pdd (63 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 8), .pdd (297 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 9), .pdd (579 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 6), .pdd (123 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 7), .pdd (191 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 8), .pdd (897 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    },
    {
      lamPrev := 522800000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000],
        ds := [4899 / 100000000, 16263 / 25000000, 86737 / 100000000, 2313 / 2000000, 154201 / 100000000, 102801 / 50000000, 34267 / 12500000, 73103 / 20000000, 243677 / 50000000, 324903 / 50000000, 108301 / 12500000, 1155211 / 100000000],
        B' := 165457 / 200,
        cert := { m := 1654, r := 57 / 100, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1700, r := 0, t := 1 }),
        ((2, 14), .pdd (159 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 15), .pdd (46 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 16), .pdd (209 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 12), .pdd (309 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 13), .pdd (373 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 14), .pdd (219 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 15), .pdd (253 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 11), .pdd (131 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 12), .pdd (813 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 13), .pdd (49 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .pdd (23 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((5, 10), .pdd (63 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 11), .pdd (163 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 12), .pdd (101 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 13), .pdd (122 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 14), .pdd (287 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((6, 9), .pdd (229 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 10), .pdd (299 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 11), .pdd (193 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 12), .pdd (48) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 13), .pdd (289 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 14), .pdd (68) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 8), .pdd (77 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 9), .pdd (258 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 10), .pdd (673 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 11), .pdd (869 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 12), .pdd (108) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 13), .pdd (130) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 7), .pdd (57) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 8), .pdd (827 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 9), .pdd (111) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 10), .pdd (144) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 11), .pdd (187) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 12), .pdd (232) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 6), .pdd (356 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 7), .pdd (116) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 8), .pdd (168) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 9), .pdd (225) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 10), .pdd (294) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 11), .pdd (379) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 6), .pdd (138) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 7), .pdd (224) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 8), .pdd (325) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 9), .pdd (435) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 10), .pdd (568) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 5), .pdd (129) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 6), .pdd (251) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 7), .pdd (409) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 8), .pdd (593) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 9), .pdd (795) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 5), .pdd (221) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 6), .pdd (431) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 7), .pdd (702) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((12, 8), .pdd (1020) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_i0_r7_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_tgt_twenty_W_P (some B_mid5_twenty_W_P) caps_20_w10_1 chain_20_P_i0_r7 = true := by
  decide +kernel

def chain_20_P_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 234812928000 / 2273,
  Dcell := 22013712,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000],
    B' := 191241 / 200,
    cert := { m := 1912, r := 41 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 114860000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 7 / 1000, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 11 / 125],
        ds := [2267 / 100000000, 1733 / 10000000, 83281 / 100000000, 55521 / 50000000, 18507 / 12500000, 197409 / 100000000, 65803 / 25000000, 7019 / 2000000, 233967 / 50000000, 623913 / 100000000, 207971 / 25000000],
        B' := 167781 / 200,
        cert := { m := 1677, r := 81 / 100, t := 6 }
      },
      closures := [
        ((2, 17), .pdd (129 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 18), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 14), .pdd (31 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 15), .pdd (39 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 16), .pdd (12 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 12), .pdd (211 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 13), .pdd (287 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .pdd (187 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .pdd (473 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((5, 10), .pdd (189 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 11), .pdd (29 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 12), .pdd (83 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 13), .pdd (113 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 14), .pdd (369 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((6, 9), .pdd (133 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 10), .pdd (112 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 11), .pdd (687 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 12), .pdd (197 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 13), .pdd (67 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 14), .pdd (35 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 8), .pdd (63 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 9), .pdd (6) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 10), .pdd (101 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 11), .pdd (31 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 12), .pdd (111 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 13), .pdd (151 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 7), .pdd (79 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 8), .pdd (677 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 9), .pdd (129 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 10), .pdd (108 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 11), .pdd (166 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 12), .pdd (238 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 6), .pdd (61 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 7), .pdd (643 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 8), .pdd (69 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 9), .pdd (131 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 10), .pdd (44) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 11), .pdd (135 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 6), .pdd (118 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 7), .pdd (62 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 8), .pdd (133 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 9), .pdd (253 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 10), .pdd (85) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 5), .pdd (69 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 6), .pdd (21 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 7), .pdd (139 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 8), .pdd (119 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((11, 9), .pdd (113) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_i0_r8_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_tgt_twenty_W_P (some B_mid5_twenty_W_P) caps_20_w10_1 chain_20_P_i0_r8 = true := by
  decide +kernel

def chain_20_P_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 4780120240000 / 1949,
  Dcell := 418260521,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000],
    B' := 93127 / 100,
    cert := { m := 1862, r := 27 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 7591100000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 21 / 2000, 21 / 1000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000],
        ds := [2267 / 100000000, 10457 / 25000000, 96881 / 100000000, 5167 / 4000000, 86117 / 50000000, 114823 / 50000000, 61239 / 20000000, 20413 / 5000000, 544347 / 100000000, 181449 / 25000000],
        B' := 80177 / 100,
        cert := { m := 1603, r := 27 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (29 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 17), .pdd (169 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 18), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 12), .pdd (37 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 13), .pdd (189 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 14), .pdd (47 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 15), .pdd (283 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 16), .pdd (84 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 11), .pdd (273 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 12), .pdd (73 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 13), .pdd (117 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .pdd (29 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((5, 10), .pdd (241 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 11), .pdd (34 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 12), .pdd (227 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 13), .pdd (58 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 14), .pdd (72 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((6, 9), .pdd (189 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 10), .pdd (57 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 11), .pdd (161 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 12), .pdd (43 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 13), .pdd (138 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 14), .pdd (171 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 8), .pdd (51 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 9), .pdd (17) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 10), .pdd (129 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 11), .pdd (363 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 12), .pdd (97 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 13), .pdd (621 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 7), .pdd (57 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 8), .pdd (219 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 9), .pdd (73 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 10), .pdd (553 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 11), .pdd (779 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 12), .pdd (104) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 6), .pdd (983 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 7), .pdd (116 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 8), .pdd (89 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 9), .pdd (371 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 10), .pdd (112) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 11), .pdd (158) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 6), .pdd (19) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 7), .pdd (224 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 8), .pdd (86) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 9), .pdd (144) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((10, 10), .pdd (217) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_i0_r9_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_tgt_twenty_W_P (some B_mid5_twenty_W_P) caps_20_w10_1 chain_20_P_i0_r9 = true := by
  decide +kernel

def chain_20_P_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 1271511983520000 / 3361,
  Dcell := 7946949897,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000],
    B' := 184261 / 200,
    cert := { m := 1842, r := 61 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 345270000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800],
        ds := [4899 / 100000000, 9389 / 12500000, 2003 / 2000000, 66767 / 50000000, 89023 / 50000000, 47479 / 20000000, 316527 / 100000000, 105509 / 25000000, 112543 / 20000000],
        B' := 157403 / 200,
        cert := { m := 1574, r := 3 / 100, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1700, r := 0, t := 1 }),
        ((2, 14), .pdd (43 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 15), .pdd (197 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 16), .pdd (56 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 12), .pdd (339 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 13), .pdd (81 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 14), .pdd (237 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 15), .pdd (136 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 11), .pdd (723 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 12), .pdd (89 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 13), .pdd (107 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .pdd (25 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((5, 10), .pdd (141 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 11), .pdd (18) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 12), .pdd (221 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 13), .pdd (53 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 14), .pdd (31) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((6, 9), .pdd (124 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 10), .pdd (333 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 11), .pdd (213 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 12), .pdd (105 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 13), .pdd (314 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 14), .pdd (147 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 8), .pdd (194 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 9), .pdd (279 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 10), .pdd (751 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 11), .pdd (96) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 12), .pdd (118) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 13), .pdd (141) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 7), .pdd (263 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 8), .pdd (833 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 9), .pdd (120) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 10), .pdd (161) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 11), .pdd (206) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 12), .pdd (254) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 6), .pdd (117 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 7), .pdd (107) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 8), .pdd (169) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 9), .pdd (244) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 10), .pdd (327) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((9, 11), .pdd (419) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_i0_r10_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_tgt_twenty_W_P (some B_mid5_twenty_W_P) caps_20_w10_1 chain_20_P_i0_r10 = true := by
  decide +kernel

def chain_20_P_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 9319220711857520000 / 1137,
  Dcell := 116490258898219,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000],
    B' := 38287 / 40,
    cert := { m := 1914, r := 7 / 20, t := 4 }
  },
  steps := [
    {
      lamPrev := 8436600000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000],
        ds := [2267 / 100000000, 10457 / 25000000, 53441 / 50000000, 14251 / 10000000, 95007 / 50000000, 253353 / 100000000, 84451 / 25000000, 225203 / 50000000],
        B' := 168941 / 200,
        cert := { m := 1689, r := 41 / 100, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (7 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 17), .pdd (163 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((2, 18), .dmax { m := 1700, r := 0, t := 1 }),
        ((3, 13), .pdd (37 / 20) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 14), .pdd (23 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 15), .pdd (279 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 16), .pdd (331 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((3, 17), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 11), .pdd (259 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 12), .pdd (347 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 13), .pdd (223 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .pdd (139 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((4, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1700, r := 0, t := 1 }),
        ((5, 10), .pdd (227 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 11), .pdd (643 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 12), .pdd (863 / 100) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 13), .pdd (111 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 14), .pdd (69 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((5, 15), .dmax { m := 1700, r := 0, t := 1 }),
        ((6, 9), .pdd (353 / 50) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 10), .pdd (54 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 11), .pdd (153 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 12), .pdd (41 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 13), .pdd (263 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((6, 14), .pdd (164 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 8), .pdd (236 / 25) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 9), .pdd (159 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 10), .pdd (121 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 11), .pdd (343 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 12), .pdd (461 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((7, 13), .pdd (296 / 5) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 7), .pdd (21 / 2) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 8), .pdd (203 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 9), .pdd (341 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 10), .pdd (52) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 11), .pdd (737 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1),
        ((8, 12), .pdd (989 / 10) { m := 1702, r := 0, t := 1 } 851 0 0 1)
      ]
    }
  ]
}

theorem chain_20_P_i0_r11_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_P facsBase20
      B_tgt_twenty_W_P (some B_mid5_twenty_W_P) caps_20_w10_1 chain_20_P_i0_r11 = true := by
  decide +kernel

private def Wlo_20_P (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_20_P (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 10

private def capsOf_20_P (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_20_w10_1

private def chainOf_20_P (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_20_P_i0_r4
  | _, 1 => chain_20_P_i0_r5
  | _, 2 => chain_20_P_i0_r6
  | _, 3 => chain_20_P_i0_r7
  | _, 4 => chain_20_P_i0_r8
  | _, 5 => chain_20_P_i0_r9
  | _, 6 => chain_20_P_i0_r10
  | _, _ => chain_20_P_i0_r11

private def ivList_20_P : List (Fin 1) := List.finRange 1

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = 20` (`k = 21`):**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_twenty_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_twenty_W_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_twenty_W_P primes_twenty_W_P
    851 16 55 1000 modulus_twenty_W_P primes_twenty_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_twenty_W_P.toFinset, q) = NQ_twenty_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_twenty_W_P_eq.symm)
  have hlog_ge : (B_tgt_twenty_W_P : ℝ) ≤ Real.log ((232792560 * NQ_twenty_W_P : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      232792560 * NQ_twenty_W_P ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_20_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 20) (M := 128)
    (by omega) hprev
    (D := 232792560) (N_Q := NQ_twenty_W_P) (Q := primes_twenty_W_P.toFinset) (facs := facsBase20)
    (tab := GcdShiftGen.dmaxTable 20) (Mn := StagedCells.sharpM_20)
    (B_tgt := B_tgt_twenty_W_P) (B_prior := (some B_mid5_twenty_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_20_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_twenty_W_P_m5 hprev hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_20_ok sharpM_20_bound_staged
    ivList_20_P Wlo_20_P Whi_20_P capsOf_20_P (fun _ => Fin 8) chainOf_20_P
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_20_P], by norm_num [Wlo_20_P]; linarith, by norm_num [Whi_20_P]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 20 := by
      have h := LonelyRunner.rieszDelta_twenty_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 20) (r_hi := 11) (by omega) hδ
      scCap20 116490258898219 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap20 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap20 r a ≤ (chainOf_20_P iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap20 4 a ≤ 169 := scCap20_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 5 a ≤ 3210 := scCap20_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 6 a ≤ 60980 := scCap20_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 7 a ≤ 1158617 := scCap20_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 8 a ≤ 22013712 := scCap20_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 9 a ≤ 418260521 := scCap20_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 10 a ≤ 7946949897 := scCap20_P_rowCap_10 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap20 11 a ≤ 116490258898219 := scCap20_P_rowCap_11 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_20_P iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 20) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_20_P iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_20_P iv ⟨7, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨7, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_20_P ⟨0, hiv⟩ ⟨0, hck⟩ = chain_20_P_i0_r4 from rfl]; dsimp only [chain_20_P_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (802) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P ⟨0, hiv⟩ ⟨1, hck⟩ = chain_20_P_i0_r5 from rfl]; dsimp only [chain_20_P_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (65073 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P ⟨0, hiv⟩ ⟨2, hck⟩ = chain_20_P_i0_r6 from rfl]; dsimp only [chain_20_P_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (10529 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P ⟨0, hiv⟩ ⟨3, hck⟩ = chain_20_P_i0_r7 from rfl]; dsimp only [chain_20_P_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2122 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P ⟨0, hiv⟩ ⟨4, hck⟩ = chain_20_P_i0_r8 from rfl]; dsimp only [chain_20_P_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (6819 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P ⟨0, hiv⟩ ⟨5, hck⟩ = chain_20_P_i0_r9 from rfl]; dsimp only [chain_20_P_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (13643 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P ⟨0, hiv⟩ ⟨6, hck⟩ = chain_20_P_i0_r10 from rfl]; dsimp only [chain_20_P_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (3361 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_P ⟨0, hiv⟩ ⟨7, hck⟩ = chain_20_P_i0_r11 from rfl]; dsimp only [chain_20_P_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (1137 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_20_w10_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_20_P, caps_20_w10_1] using hRle) (by simpa [capsOf_20_P, caps_20_w10_1] using hcap_ne) s hs
      simpa [Whi_20_P] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_20_P_i0_r4_ok
      · exact chain_20_P_i0_r5_ok
      · exact chain_20_P_i0_r6_ok
      · exact chain_20_P_i0_r7_ok
      · exact chain_20_P_i0_r8_ok
      · exact chain_20_P_i0_r9_ok
      · exact chain_20_P_i0_r10_ok
      · exact chain_20_P_i0_r11_ok

end LonelyRunner.TwentyOneWCerts.TrackP
