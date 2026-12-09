module

public import LonelyRunner.Sieve.FlagDispatch
public import LonelyRunner.Sieve.StagedCells
public import LonelyRunner.Sieve.SchurShapeWCerts20
public import LonelyRunner.Sieve.RelationCaps
public import LonelyRunner.Sieve.GenumCaps
public import LonelyRunner.Sieve.Bounds20_21

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 21` (`n = 20`) Certificates

Generated deterministically by `scripts/emit_multirank_w_certs.py`.
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 128,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 999.0000`
- **Track `G` (parameterized on `GenumCaps.HasRelationCellCaps 20 GenumCaps.genumCaps20`):** `140` primes `[23..881]`, `ln(D · ∏ Q) = 822.9749 > B_tgt = 822.9500` across `2` `W`-intervals.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.TwentyOneWCerts.TrackG

open scoped BigOperators Matrix
open LonelyRunner.FlagDispatch
open LonelyRunner.WeightedRounding
open LonelyRunner.SchurShapeW
open LonelyRunner.SchurShapeWCerts
open LonelyRunner.RppWSlice
open LonelyRunner.RelationCaps
open LonelyRunner.GenumCaps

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

/-! ## §4  Track `G` (`GenumCaps.HasRelationCellCaps 20 GenumCaps.genumCaps20`, `140` primes, `B_tgt = 822.9500`) -/

/-- Combined Track `G` relation-rank partition for `n = 20` (`k = 21`):
merges `GenumCaps.HasRelationCellCaps 20 GenumCaps.genumCaps20` (for cells present in `GenumCaps.genumCaps20`,
automatically eliminating `maxg = 0` cells) with `RelationCaps*.rankR_det_le_scCap20` (for all other cells),
plus sharp odd-weight Hadamard overflow `≤ (19) ^ 11` for `R > 11`. -/
private def effCapG_20 (r a : ℕ) : ℕ :=
  match GenumCaps.cellMaxg? GenumCaps.genumCaps20 r a with
  | some m => min (scCap20 r a) m
  | none => scCap20 r a

private theorem exists_dual_basis_genum_20
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 20 GenumCaps.genumCaps20)
    {v : Fin 20 → ℕ} (hv : IsCounterexample v) :
    (∃ (r a : ℕ) (h : Fin r → Fin 20 → ℤ),
      4 ≤ r ∧ r ≤ 11 ∧ r + 1 ≤ a ∧ a ≤ 20 ∧ 0 < effCapG_20 r a ∧
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r, ∑ s : Fin 20, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (effCapG_20 r a : ℝ)) ∨
    (∃ (h : Fin 11 → Fin 20 → ℤ),
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin 11, ∑ s : Fin 20, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ ((116490258898219 : ℕ) : ℝ)) := by
  classical
  have hv_inj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hδ_lo : (14 : ℝ) / 3 ≤ rieszDelta 20 := by
    have h := LonelyRunner.rieszDelta_twenty_ge; push_cast at h; linarith
  have hδ_pos : 0 < rieszDelta 20 := by linarith
  obtain ⟨R, h_raw, _, hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ := exists_greedy_odd_basis v
  have hriesz_orig := riesz_odd_sub_even_gt_delta (by omega : 2 ≤ 20) hv.1 hv.2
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
        (rieszDelta 20 + (l1Weight h : ℝ)) / (2 : ℝ) ^ l1Weight h :=
      Finset.sum_nonneg fun h _ => div_nonneg (by positivity) (by positivity)
    linarith
  let U : Submodule ℚ (Fin 20 → ℚ) := Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k))
  let S : Finset (Fin 20) := Finset.univ.filter fun s : Fin 20 => ∃ k : Fin R, h_raw k s ≠ 0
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
      let emb : Fin S.card ↪o Fin 20 := S.orderEmbOfFin rfl
      let v_sub : Fin S.card → ℕ := fun i => v (emb i)
      let h_sub : Fin R → Fin S.card → ℤ := fun k i => h_raw k (emb i)
      have hraw_zero_out : ∀ (k : Fin R) (s : Fin 20), s ∉ S → h_raw k s = 0 := by
        intro k s hs; by_contra hne; exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨k, hne⟩⟩)
      have hspan_zero_out : ∀ {x : Fin 20 → ℤ}, vecQ x ∈ U → ∀ s ∉ S, x s = 0 := by
        intro x hx s hs
        have hq : vecQ x s = 0 := by
          refine Submodule.span_induction (p := fun y _ => y s = 0) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨k, rfl⟩; simp [vecQ, hraw_zero_out k s hs]
          · simp
          · intro y₁ y₂ _ _ h1 h2; simp [h1, h2]
          · intro c y _ hy; simp [hy]
        exact Int.cast_eq_zero.mp hq
      have hO_zero_out : ∀ {x : Fin 20 → ℤ},
          x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) → ∀ s ∉ S, x s = 0 :=
        fun hx => hspan_zero_out (hh_span _ hx)
      have hext_restrict : ∀ {x : Fin 20 → ℤ}, (∀ s ∉ S, x s = 0) →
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
      have ha_le : S.card ≤ 20 := (Finset.card_le_univ S).trans (by simp)
      -- First obtain `scCap` bound via support restriction
      have hodd_sum_eq :
          ∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 20 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
          ∑ y ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 20 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y := by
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
            (rieszDelta 20 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y ≤
          ∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
            (rieszDelta 20 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
        let imgE := ((ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))).image (extendFromSupport S rfl)
        have hsubE : imgE ⊆ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨hext_mem_ter.mp hy.1, ?_, by rw [extendFromSupport_l1Weight]; exact hy.2.2⟩
          intro h0; apply hy.2.1; rw [← hrestrict_ext y, h0]; rfl
        have hEq_img :
            ∑ y ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 20 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y =
            ∑ x ∈ imgE, (rieszDelta 20 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
          rw [Finset.sum_image (fun y₁ _ y₂ _ h => by rw [← hrestrict_ext y₁, ← hrestrict_ext y₂, h])]
          exact Finset.sum_congr rfl fun y _ => by rw [extendFromSupport_l1Weight]
        rw [hEq_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubE fun x _ _ => div_nonneg (by positivity) (by positivity)
      have hriesz_sub :
          rieszDelta 20 <
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
              (rieszDelta 20 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 20 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by linarith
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
      obtain ⟨b_sc, hb_sc_li, hb_sc_v, _, hb_sc_det⟩ := rankR_det_le_scCap20 (by omega) (by omega) hRa ha_le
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
      have hsc_pos : 0 < scCap20 R S.card := by
        have hposR : (0 : ℝ) < (scCap20 R S.card : ℝ) :=
          lt_of_lt_of_le (gramMat_det_pos_of_linearIndependent hb_sc_li) hb_sc_det
        exact_mod_cast hposR
      -- Now combine with `GenumCaps.cellMaxg? GenumCaps.genumCaps20 R S.card`!
      cases hopt : GenumCaps.cellMaxg? GenumCaps.genumCaps20 R S.card with
      | none =>
        refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
          by omega, hle, hRa, ha_le, by simpa [effCapG_20, hopt] using hsc_pos,
          hext_sc.1, hext_sc.2.1, ?_⟩
        simpa [effCapG_20, hopt] using hext_sc.2.2.2.1.trans_le hb_sc_det
      | some m_g =>
        have hmem := GenumCaps.mem_of_cellMaxg?_eq_some hopt
        have hsupp_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k)))).card = S.card :=
          congrArg Finset.card hS_eq_supp
        obtain ⟨hm_ne0, b_g, hb_g_li, hb_g_v, _, hb_g_det⟩ :=
          hgenum v hv.1 hv_inj hv.2 ⟨R, S.card, m_g⟩ hmem h_raw
            ⟨hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ hsupp_card
        have hm_pos : 0 < m_g := Nat.pos_of_ne_zero hm_ne0
        have heff_pos : 0 < effCapG_20 R S.card := by
          simp only [effCapG_20, hopt]; exact lt_min hsc_pos hm_pos
        by_cases hcmp : scCap20 R S.card ≤ m_g
        · refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
            by omega, hle, hRa, ha_le, heff_pos, hext_sc.1, hext_sc.2.1, ?_⟩
          have hmin : effCapG_20 R S.card = scCap20 R S.card := by
            simp [effCapG_20, hopt, Nat.min_eq_left hcmp]
          rw [hmin]; exact hext_sc.2.2.2.1.trans_le hb_sc_det
        · refine ⟨R, S.card, b_g, by omega, hle, hRa, ha_le, heff_pos, hb_g_li, hb_g_v, ?_⟩
          have hmin : effCapG_20 R S.card = m_g := by
            simp [effCapG_20, hopt, Nat.min_eq_right (Nat.le_of_not_ge hcmp)]
          rw [hmin, ← gramMat_eq_mul_transpose (fun k s => (b_g k s : ℝ))]
          exact hb_g_det
    · right
      let b_tr : Fin 11 → Fin 20 → ℤ := fun k => h_raw ⟨k.1, by omega⟩
      have hb_liQ : LinearIndependent ℚ (fun k : Fin 11 => vecQ (b_tr k)) :=
        hh_li.comp (fun k : Fin 11 => (⟨k.1, by omega⟩ : Fin R))
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      have hb_liR : LinearIndependent ℝ (fun k : Fin 11 => vecR (b_tr k)) :=
        linearIndependent_real_of_rat hb_liQ
      have hb_v : ∀ k : Fin 11, ∑ s : Fin 20, b_tr k s * (v s : ℤ) = 0 :=
        fun k => (mem_ternaryRels.mp (Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)).1).2
      have hdet_tr : (gramMat (fun k : Fin 11 => vecR (b_tr k))).det ≤ ((116490258898219 : ℕ) : ℝ) := by
        have hhad := gramMat_det_le_prod_normSq (fun k : Fin 11 => vecR (b_tr k))
        have hterm : ∀ k : Fin 11, normSq (vecR (b_tr k)) ≤ (19 : ℝ) := fun k => by
          have hkO := Finset.mem_filter.mp (hh_O ⟨k.1, by omega⟩)
          have htern := (mem_ternaryRels.mp hkO.1).1
          have hns_eq : normSq (vecR (b_tr k)) = (l1Weight (b_tr k) : ℝ) := by
            unfold normSq l1Weight vecR
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rcases htern s with hs | hs | hs <;> simp [b_tr, hs]
          rw [hns_eq]
          have hle_n : l1Weight (b_tr k) ≤ 20 := by
            unfold l1Weight
            calc ∑ s : Fin 20, (b_tr k s).natAbs
                ≤ ∑ _s : Fin 20, 1 := Finset.sum_le_sum fun s _ => by
                    rcases htern s with hs | hs | hs <;> simp [b_tr, hs]
              _ = 20 := by simp
          have hodd : l1Weight (b_tr k) % 2 = 1 := Nat.odd_iff.mp hkO.2
          exact_mod_cast (by omega : l1Weight (b_tr k) ≤ 19)
        have hprod : ∏ k : Fin 11, normSq (vecR (b_tr k)) ≤ ((116490258898219 : ℕ) : ℝ) := by
          calc ∏ k : Fin 11, normSq (vecR (b_tr k))
              ≤ ∏ _k : Fin 11, (19 : ℝ) :=
                prod_le_prod_nonneg Finset.univ (fun k _ => normSq_nonneg _) (fun k _ => hterm k)
            _ = ((116490258898219 : ℕ) : ℝ) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
        exact hhad.trans hprod
      refine ⟨b_tr, hb_liR, hb_v, ?_⟩
      rw [← gramMat_eq_mul_transpose (fun k s => (b_tr k s : ℝ))]
      exact hdet_tr


private theorem effCapG_20_zero_4 : ∀ a, 5 ≤ a → a ≤ 20 → effCapG_20 4 a = 0 := by
  decide +kernel
private theorem effCapG_20_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 20 → effCapG_20 5 a ≤ 699 := by
  decide +kernel
private theorem effCapG_20_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 20 → effCapG_20 6 a ≤ 60980 := by
  decide +kernel
private theorem effCapG_20_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 20 → effCapG_20 7 a ≤ 1158617 := by
  decide +kernel
private theorem effCapG_20_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 20 → effCapG_20 8 a ≤ 22013712 := by
  decide +kernel
private theorem effCapG_20_rowCap_9 : ∀ a, 10 ≤ a → a ≤ 20 → effCapG_20 9 a ≤ 418260521 := by
  decide +kernel
private theorem effCapG_20_rowCap_10 : ∀ a, 11 ≤ a → a ≤ 20 → effCapG_20 10 a ≤ 7946949897 := by
  decide +kernel
private theorem effCapG_20_rowCap_11 : ∀ a, 12 ≤ a → a ≤ 20 → effCapG_20 11 a ≤ 116490258898219 := by
  decide +kernel

def B_tgt_twenty_W_G : ℚ := 16459 / 20
def primes_twenty_W_G : List ℕ := [
  23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
  269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
  461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
  571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769,
  773, 787, 797, 809, 811, 839, 853, 857, 859, 863, 877, 881
]
def NQ_twenty_W_G : ℕ := 11130257083779864196970831867309218213817982056645905850948934659896739409777228506420649632082967090986757518591716880841824363220309470801538910181443722231186526756020895127879450936036705979919718864622188441452956458696729090957804037030075360252321536702937881755859259326788687866155812450029678858663381311357892207313627469627002185651797451
def modulus_twenty_W_G : ℕ := 2591041039991249062865184195720493219593315417000665436561380928750091302854930053714639464715652041506560208852213367486383248584425685700135494840748348594126823401042599590310584754794381039032819948975692680088243853588545828710540053758566040106060176472210869014923771978387015227403348939122281017486126713727160803144590061540792083923477197219764560

theorem primes_twenty_W_G_primeCert_ok :
    StagedCells.checkPrimeCert 232792560 B_tgt_twenty_W_G primes_twenty_W_G
      823 1 5 100 modulus_twenty_W_G = true := by
  decide +kernel

private theorem mod_twenty_W_G_eq : 232792560 * NQ_twenty_W_G = modulus_twenty_W_G := by
  decide +kernel

def B_mid0_twenty_W_G : ℚ := 1005

def chain_20_G_m0_r0 : WIntervalChainRat := {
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
        Rs := [7 / 2000, 21 / 2000, 13 / 1000, 13 / 1000, 33 / 2000, 41 / 2000, 57 / 2000, 69 / 2000, 3 / 80, 89 / 2000, 107 / 2000, 4 / 63, 13 / 168, 2 / 21, 5 / 42, 16 / 105, 17 / 84, 2 / 7, 19 / 42],
        ds := [4899 / 100000000, 15249 / 100000000, 5083 / 25000000, 2711 / 10000000, 8259 / 20000000, 29597 / 50000000, 3837 / 4000000, 1279 / 1000000, 85267 / 50000000, 229577 / 100000000, 351563 / 100000000, 468751 / 100000000, 782549 / 100000000, 1232869 / 100000000, 510153 / 25000000, 723737 / 20000000, 27713 / 390625, 8134107 / 50000000, 12300357 / 25000000],
        B' := 2033 / 2,
        cert := { m := 2033, r := 0, t := 1 }
      },
      closures := [
        ((1, 19), .dmax { m := 2010, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 2010, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 2010, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 2010, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 2010, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 2010, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 2010, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 2010, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 2010, r := 0, t := 1 }),
        ((5, 14), .pdd (19700000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((5, 15), .dmax { m := 2010, r := 0, t := 1 }),
        ((6, 13), .pdd (143000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((6, 14), .pdd (58600000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((7, 11), .pdd (2880000000) { m := 2074, r := 0, t := 1 } 1038 1 6 10),
        ((7, 12), .pdd (815000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((7, 13), .pdd (285000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((8, 10), .pdd (32400000000) { m := 2074, r := 0, t := 1 } 1038 1 6 10),
        ((8, 11), .pdd (6910000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((8, 12), .pdd (1950000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((9, 9), .pdd (676000000000) { m := 2074, r := 0, t := 1 } 1038 1 6 10),
        ((9, 10), .pdd (97600000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((9, 11), .pdd (20800000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((10, 9), .pdd (1440000000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((10, 10), .pdd (208000000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1),
        ((11, 8), .pdd (31800000000000) { m := 2074, r := 7 / 10, t := 4 } 1038 8 76 1000),
        ((11, 9), .pdd (2630000000000) { m := 2074, r := 0, t := 1 } 1038 0 0 1)
      ]
    },
    {
      lamPrev := 310250000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 21 / 2000, 13 / 1000, 13 / 1000, 9 / 500, 1 / 40, 61 / 2000, 37 / 1000, 89 / 2000, 101 / 2000, 109 / 2000, 4 / 63, 13 / 168, 2 / 21, 5 / 42, 16 / 105, 17 / 84, 2 / 7, 19 / 42],
        ds := [1041 / 10000000, 1389 / 10000000, 1853 / 10000000, 2471 / 10000000, 5727 / 10000000, 1909 / 2500000, 5091 / 5000000, 13577 / 10000000, 18103 / 10000000, 12069 / 5000000, 6437 / 2000000, 21457 / 5000000, 39127 / 5000000, 61643 / 5000000, 204061 / 10000000, 90467 / 2500000, 177363 / 2500000, 1626821 / 10000000, 2460071 / 5000000],
        B' := 100541 / 100,
        cert := { m := 2010, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 2010, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 2010, r := 0, t := 1 }),
        ((5, 13), .pdd (13300000) { m := 2033, r := 0, t := 1 } 1017 1 5 10),
        ((5, 14), .pdd (5950000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((5, 15), .dmax { m := 2010, r := 0, t := 1 }),
        ((6, 12), .pdd (78200000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((6, 13), .pdd (30300000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((6, 14), .pdd (13600000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((7, 11), .pdd (628000000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((7, 12), .pdd (201000000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((7, 13), .pdd (77700000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((8, 10), .pdd (5900000000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((8, 11), .pdd (1460000000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((8, 12), .pdd (467000000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((9, 9), .pdd (72200000000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((9, 10), .pdd (12600000000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((9, 11), .pdd (3120000000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((10, 8), .pdd (1600000000000) { m := 2033, r := 0, t := 1 } 1017 64 78 10000),
        ((10, 9), .pdd (169000000000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((10, 10), .pdd (29500000000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((11, 8), .pdd (4250000000000) { m := 2033, r := 0, t := 1 } 1017 0 0 1),
        ((11, 9), .pdd (448000000000) { m := 2033, r := 0, t := 1 } 1017 0 0 1)
      ]
    },
    {
      lamPrev := 102330000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 13 / 1000, 13 / 1000, 13 / 1000, 41 / 2000, 1 / 40, 33 / 1000, 77 / 2000, 89 / 2000, 109 / 2000, 109 / 2000, 67 / 1000, 13 / 168, 2 / 21, 5 / 42, 16 / 105, 17 / 84, 2 / 7, 19 / 42],
        ds := [1041 / 10000000, 1389 / 10000000, 1853 / 10000000, 2471 / 10000000, 719 / 1250000, 767 / 1000000, 10227 / 10000000, 3409 / 2500000, 9091 / 5000000, 24243 / 10000000, 8081 / 2500000, 51723 / 10000000, 13793 / 2000000, 61643 / 5000000, 204061 / 10000000, 90467 / 2500000, 177363 / 2500000, 1626821 / 10000000, 2460071 / 5000000],
        B' := 2009 / 2,
        cert := { m := 2009, r := 0, t := 1 }
      },
      closures := [
        ((2, 15), .dmax { m := 2010, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 2010, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 2010, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 2010, r := 0, t := 1 }),
        ((5, 13), .pdd (5800000) { m := 2010, r := 0, t := 1 } 1006 0 0 1),
        ((5, 14), .pdd (2720000) { m := 2010, r := 0, t := 1 } 1006 0 0 1),
        ((5, 15), .dmax { m := 2010, r := 0, t := 1 }),
        ((7, 10), .pdd (938000000) { m := 2010, r := 0, t := 1 } 1006 1 5 10),
        ((7, 11), .pdd (252000000) { m := 2010, r := 0, t := 1 } 1006 0 0 1),
        ((7, 12), .pdd (86000000) { m := 2010, r := 0, t := 1 } 1006 0 0 1),
        ((7, 13), .pdd (35200000) { m := 2010, r := 0, t := 1 } 1006 0 0 1),
        ((8, 9), .pdd (12300000000) { m := 2010, r := 0, t := 1 } 1006 1 5 10),
        ((8, 10), .pdd (2370000000) { m := 2010, r := 0, t := 1 } 1006 0 0 1),
        ((8, 11), .pdd (636000000) { m := 2010, r := 0, t := 1 } 1006 0 0 1),
        ((8, 12), .pdd (217000000) { m := 2010, r := 0, t := 1 } 1006 0 0 1),
        ((10, 8), .pdd (439000000000) { m := 2010, r := 0, t := 1 } 1006 0 0 1),
        ((10, 9), .pdd (52600000000) { m := 2010, r := 0, t := 1 } 1006 0 0 1),
        ((10, 10), .pdd (10100000000) { m := 2010, r := 0, t := 1 } 1006 0 0 1),
        ((12, 7), .pdd (38100000000000) { m := 2010, r := 0, t := 1 } 1006 0 0 1),
        ((12, 8), .pdd (2240000000000) { m := 2010, r := 0, t := 1 } 1006 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m0_r0_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid0_twenty_W_G none caps_20_w10_1 chain_20_G_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_twenty_W_G_m0
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (_hgenum : GenumCaps.HasRelationCellCaps 20 GenumCaps.genumCaps20)
    (hprime_divs : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_twenty_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 20 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_twenty_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_twenty_W_G primes_twenty_W_G
    823 1 5 100 modulus_twenty_W_G primes_twenty_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_twenty_W_G.toFinset, q) = NQ_twenty_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_twenty_W_G_eq.symm)
  have hdvd : 232792560 * NQ_twenty_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_20_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 20) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_twenty_W_G) (Q := primes_twenty_W_G.toFinset) (facs := facsBase20)
    (tab := GcdShiftGen.dmaxTable 20) (Mn := StagedCells.sharpM_20)
    (B_mid := B_mid0_twenty_W_G) (H0 := 2217) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_20_ok hdvd GcdShiftGen.checkDmaxTable_20_ok sharpM_20_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_20_w10_1 chain_20_G_m0_r0
    rfl (by norm_num [chain_20_G_m0_r0]) rfl (by norm_num [chain_20_G_m0_r0])
    (fun k₀ hmax => h0_shape_twenty_2217 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_20_G_m0_r0, caps_20_w10_1] using rppAllOKWRat_of_checkRatCapsNat caps_20_w10_1_ok j hj1 hjle R hR0
        (by simpa [caps_20_w10_1] using hRle) (by simpa [caps_20_w10_1] using hcap_ne) s hs)
    chain_20_G_m0_r0_ok

def B_mid1_twenty_W_G : ℚ := 884

def chain_20_G_m1_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 37280000 / 21691,
  Dcell := 699,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000],
    B' := 24783 / 25,
    cert := { m := 1982, r := 16 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 7340900000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 19 / 2000, 13 / 1000, 41 / 2000, 27 / 1000, 9 / 250, 21 / 500, 89 / 2000, 109 / 2000, 29 / 500, 67 / 1000, 13 / 168, 2 / 21],
        ds := [2267 / 100000000, 9831 / 100000000, 23783 / 100000000, 31711 / 100000000, 2519 / 4000000, 83967 / 100000000, 111957 / 100000000, 149277 / 100000000, 49759 / 25000000, 132691 / 50000000, 353843 / 100000000, 471791 / 100000000, 125811 / 20000000, 1232869 / 100000000],
        B' := 19353 / 20,
        cert := { m := 1935, r := 3 / 10, t := 4 }
      },
      closures := [
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 13), .pdd (2050000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((5, 14), .pdd (1090000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 11), .pdd (29200000) { m := 1982, r := 0, t := 1 } 992 1 6 10),
        ((6, 12), .pdd (11100000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((6, 13), .pdd (4990000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((6, 14), .pdd (2660000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((7, 10), .pdd (191000000) { m := 1982, r := 3 / 5, t := 2 } 992 4 17 100),
        ((7, 11), .pdd (58700000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((7, 12), .pdd (22400000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((7, 13), .pdd (10000000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((8, 9), .pdd (2050000000) { m := 1982, r := 3 / 5, t := 4 } 992 64 106 10000),
        ((8, 10), .pdd (468000000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((8, 11), .pdd (144000000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((8, 12), .pdd (54800000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((9, 9), .pdd (6250000000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((9, 10), .pdd (1420000000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((9, 11), .pdd (437000000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((10, 8), .pdd (75500000000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((10, 9), .pdd (11200000000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((10, 10), .pdd (2550000000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((11, 7), .pdd (2630000000000) { m := 1982, r := 3 / 5, t := 2 } 992 4 17 100),
        ((11, 8), .pdd (206000000000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((11, 9), .pdd (30500000000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((12, 7), .pdd (4940000000000) { m := 1982, r := 0, t := 1 } 992 0 0 1),
        ((12, 8), .pdd (386000000000) { m := 1982, r := 0, t := 1 } 992 0 0 1)
      ]
    },
    {
      lamPrev := 688120000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 21 / 2000, 33 / 2000, 1 / 40, 61 / 2000, 19 / 500, 89 / 2000, 109 / 2000, 121 / 2000, 67 / 1000, 139 / 2000, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 9831 / 100000000, 7999 / 25000000, 51083 / 100000000, 68111 / 100000000, 18163 / 20000000, 121087 / 100000000, 3229 / 2000000, 215267 / 100000000, 287023 / 100000000, 191349 / 50000000, 102053 / 20000000, 90849 / 12500000, 30283 / 3125000],
        B' := 95461 / 100,
        cert := { m := 1909, r := 11 / 50, t := 4 }
      },
      closures := [
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 14), .pdd (108000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 12), .pdd (797000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((5, 13), .pdd (402000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((5, 14), .pdd (236000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 11), .pdd (4850000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((6, 12), .pdd (2130000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((6, 13), .pdd (1070000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((6, 14), .pdd (630000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((7, 9), .pdd (107000000) { m := 1935, r := 0, t := 1 } 968 1 35 100),
        ((7, 10), .pdd (30300000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((7, 11), .pdd (11000000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((7, 12), .pdd (4840000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((7, 13), .pdd (2440000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((8, 9), .pdd (255000000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((8, 10), .pdd (72000000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((8, 11), .pdd (26200000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((8, 12), .pdd (11500000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((9, 8), .pdd (2470000000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((9, 9), .pdd (482000000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((9, 10), .pdd (136000000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((9, 11), .pdd (49500000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((10, 7), .pdd (51700000000) { m := 1935, r := 0, t := 1 } 968 1 3 10),
        ((10, 8), .pdd (5820000000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((10, 9), .pdd (1140000000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((10, 10), .pdd (321000000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((11, 7), .pdd (116000000000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((11, 8), .pdd (13100000000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((11, 9), .pdd (2560000000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((12, 6), .pdd (7010000000000) { m := 1935, r := 3 / 10, t := 2 } 968 2 17 100),
        ((12, 7), .pdd (326000000000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((12, 8), .pdd (36700000000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((13, 6), .pdd (9690000000000) { m := 1935, r := 0, t := 1 } 968 0 0 1),
        ((13, 7), .pdd (451000000000) { m := 1935, r := 0, t := 1 } 968 0 0 1)
      ]
    },
    {
      lamPrev := 186750000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 21 / 2000, 37 / 2000, 13 / 500, 37 / 1000, 89 / 2000, 107 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 717 / 4000000, 23901 / 100000000, 13169 / 25000000, 14047 / 20000000, 93647 / 100000000, 124863 / 100000000, 41621 / 25000000, 221979 / 100000000, 73993 / 25000000, 39463 / 10000000, 263087 / 50000000, 350783 / 50000000, 467711 / 50000000],
        B' := 47473 / 50,
        cert := { m := 1898, r := 23 / 25, t := 6 }
      },
      closures := [
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 13), .pdd (77100) { m := 1909, r := 0, t := 1 } 955 1 3 10),
        ((4, 14), .pdd (47800) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 11), .pdd (726000) { m := 1909, r := 0, t := 1 } 955 1 3 10),
        ((5, 12), .pdd (344000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((5, 13), .pdd (185000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((5, 14), .pdd (115000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 10), .pdd (3460000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((6, 11), .pdd (1390000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((6, 12), .pdd (656000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((6, 13), .pdd (353000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((6, 14), .pdd (219000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((7, 9), .pdd (25300000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((7, 10), .pdd (8020000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((7, 11), .pdd (3210000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((7, 12), .pdd (1520000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((7, 13), .pdd (818000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((8, 8), .pdd (232000000) { m := 1909, r := 1 / 5, t := 2 } 955 4 97 1000),
        ((8, 9), .pdd (52800000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((8, 10), .pdd (16800000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((8, 11), .pdd (6710000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((8, 12), .pdd (3180000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((10, 7), .pdd (8800000000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((10, 8), .pdd (1210000000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((10, 9), .pdd (276000000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((10, 10), .pdd (87500000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((12, 6), .pdd (581000000000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((12, 7), .pdd (35800000000) { m := 1909, r := 0, t := 1 } 955 0 0 1),
        ((12, 8), .pdd (4940000000) { m := 1909, r := 0, t := 1 } 955 0 0 1)
      ]
    },
    {
      lamPrev := 111620000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 11 / 1000, 41 / 2000, 29 / 1000, 37 / 1000, 89 / 2000, 109 / 2000, 117 / 2000, 67 / 1000, 71 / 1000, 21 / 250, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 2471 / 12500000, 13179 / 50000000, 13153 / 25000000, 1403 / 2000000, 46767 / 50000000, 124713 / 100000000, 41571 / 25000000, 13857 / 6250000, 295617 / 100000000, 394157 / 100000000, 525543 / 100000000, 28029 / 4000000, 9343 / 1000000],
        B' := 23691 / 25,
        cert := { m := 1895, r := 7 / 25, t := 4 }
      },
      closures := [
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 13), .pdd (50500) { m := 1898, r := 0, t := 1 } 950 1 5 10),
        ((4, 14), .pdd (32000) { m := 1898, r := 0, t := 1 } 950 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 11), .pdd (429000) { m := 1898, r := 9 / 10, t := 4 } 950 8 67 1000),
        ((5, 12), .pdd (210000) { m := 1898, r := 0, t := 1 } 950 0 0 1),
        ((5, 13), .pdd (116000) { m := 1898, r := 0, t := 1 } 950 0 0 1),
        ((5, 14), .pdd (73200) { m := 1898, r := 0, t := 1 } 950 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((8, 8), .pdd (137000000) { m := 1898, r := 0, t := 1 } 950 0 0 1),
        ((8, 9), .pdd (33000000) { m := 1898, r := 0, t := 1 } 950 0 0 1),
        ((8, 10), .pdd (11000000) { m := 1898, r := 0, t := 1 } 950 0 0 1),
        ((8, 11), .pdd (4560000) { m := 1898, r := 0, t := 1 } 950 0 0 1),
        ((8, 12), .pdd (2230000) { m := 1898, r := 0, t := 1 } 950 0 0 1),
        ((9, 7), .pdd (2440000000) { m := 1898, r := 9 / 10, t := 4 } 950 8 67 1000),
        ((9, 8), .pdd (365000000) { m := 1898, r := 0, t := 1 } 950 0 0 1),
        ((9, 9), .pdd (88000000) { m := 1898, r := 0, t := 1 } 950 0 0 1),
        ((9, 10), .pdd (29300000) { m := 1898, r := 0, t := 1 } 950 0 0 1),
        ((9, 11), .pdd (12200000) { m := 1898, r := 0, t := 1 } 950 0 0 1),
        ((11, 6), .pdd (188000000000) { m := 1898, r := 9 / 10, t := 2 } 950 1 5 10),
        ((11, 7), .pdd (13000000000) { m := 1898, r := 0, t := 1 } 950 0 0 1),
        ((11, 8), .pdd (1940000000) { m := 1898, r := 0, t := 1 } 950 0 0 1),
        ((11, 9), .pdd (467000000) { m := 1898, r := 0, t := 1 } 950 0 0 1)
      ]
    },
    {
      lamPrev := 92999000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 23 / 2000, 41 / 2000, 3 / 100, 37 / 1000, 89 / 2000, 109 / 2000, 121 / 2000, 67 / 1000, 147 / 2000, 21 / 250, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 2023 / 10000000, 7599 / 25000000, 26273 / 50000000, 35031 / 50000000, 11677 / 12500000, 24911 / 20000000, 83037 / 50000000, 221433 / 100000000, 59049 / 20000000, 393661 / 100000000, 262441 / 50000000, 699843 / 100000000, 1493 / 160000],
        B' := 23653 / 25,
        cert := { m := 1892, r := 6 / 25, t := 4 }
      },
      closures := [
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 11), .pdd (360000) { m := 1895, r := 0, t := 1 } 948 1 36 100),
        ((5, 12), .pdd (178000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((5, 13), .pdd (98700) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((5, 14), .pdd (63000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((9, 7), .pdd (1800000000) { m := 1895, r := 1 / 5, t := 2 } 948 4 9 100),
        ((9, 8), .pdd (277000000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((9, 9), .pdd (68300000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((9, 10), .pdd (23100000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((9, 11), .pdd (9710000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((11, 6), .pdd (130000000000) { m := 1895, r := 0, t := 1 } 948 1 3 10),
        ((11, 7), .pdd (9320000000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((11, 8), .pdd (1430000000) { m := 1895, r := 0, t := 1 } 948 0 0 1),
        ((11, 9), .pdd (353000000) { m := 1895, r := 0, t := 1 } 948 0 0 1)
      ]
    },
    {
      lamPrev := 79903000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 3 / 250, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 31 / 500, 67 / 1000, 151 / 2000, 21 / 250, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 2023 / 10000000, 4387 / 12500000, 52477 / 100000000, 6997 / 10000000, 46647 / 50000000, 15549 / 12500000, 165857 / 100000000, 221143 / 100000000, 147429 / 50000000, 49143 / 12500000, 524193 / 100000000, 174731 / 25000000, 931899 / 100000000],
        B' := 47241 / 50,
        cert := { m := 1889, r := 16 / 25, t := 6 }
      },
      closures := [
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 11), .pdd (316000) { m := 1892, r := 0, t := 1 } 947 1 8 10),
        ((5, 12), .pdd (158000) { m := 1892, r := 0, t := 1 } 947 0 0 1),
        ((5, 13), .pdd (88300) { m := 1892, r := 0, t := 1 } 947 0 0 1),
        ((5, 14), .pdd (56700) { m := 1892, r := 0, t := 1 } 947 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((9, 7), .pdd (1420000000) { m := 1892, r := 0, t := 1 } 947 4 22 100),
        ((9, 8), .pdd (223000000) { m := 1892, r := 0, t := 1 } 947 0 0 1),
        ((9, 9), .pdd (55900000) { m := 1892, r := 0, t := 1 } 947 0 0 1),
        ((9, 10), .pdd (19100000) { m := 1892, r := 0, t := 1 } 947 0 0 1),
        ((9, 11), .pdd (8150000) { m := 1892, r := 0, t := 1 } 947 0 0 1),
        ((11, 6), .pdd (96100000000) { m := 1892, r := 0, t := 1 } 947 4 22 100),
        ((11, 7), .pdd (7130000000) { m := 1892, r := 0, t := 1 } 947 0 0 1),
        ((11, 8), .pdd (1120000000) { m := 1892, r := 0, t := 1 } 947 0 0 1),
        ((11, 9), .pdd (281000000) { m := 1892, r := 0, t := 1 } 947 0 0 1)
      ]
    },
    {
      lamPrev := 70208000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 1 / 80, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 127 / 2000, 67 / 1000, 31 / 400, 21 / 250, 21 / 250, 193 / 2000],
        ds := [2267 / 100000000, 2023 / 10000000, 9999 / 25000000, 53827 / 100000000, 7177 / 10000000, 47847 / 50000000, 127593 / 100000000, 42531 / 25000000, 226833 / 100000000, 60489 / 20000000, 403261 / 100000000, 268841 / 50000000, 71691 / 10000000, 23897 / 2500000],
        B' := 23518 / 25,
        cert := { m := 1881, r := 11 / 25, t := 4 }
      },
      closures := [
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((9, 7), .pdd (1140000000) { m := 1889, r := 3 / 5, t := 2 } 945 1 1 10),
        ((9, 8), .pdd (183000000) { m := 1889, r := 0, t := 1 } 945 0 0 1),
        ((9, 9), .pdd (46600000) { m := 1889, r := 0, t := 1 } 945 0 0 1),
        ((9, 10), .pdd (16200000) { m := 1889, r := 0, t := 1 } 945 0 0 1),
        ((9, 11), .pdd (6940000) { m := 1889, r := 0, t := 1 } 945 0 0 1),
        ((11, 6), .pdd (73400000000) { m := 1889, r := 3 / 5, t := 2 } 945 1 18 100),
        ((11, 7), .pdd (5600000000) { m := 1889, r := 0, t := 1 } 945 0 0 1),
        ((11, 8), .pdd (898000000) { m := 1889, r := 0, t := 1 } 945 0 0 1),
        ((11, 9), .pdd (229000000) { m := 1889, r := 0, t := 1 } 945 0 0 1),
        ((14, 5), .pdd (38000000000000) { m := 1889, r := 3 / 5, t := 2 } 945 1 18 100),
        ((14, 6), .pdd (784000000000) { m := 1889, r := 0, t := 1 } 945 0 0 1)
      ]
    },
    {
      lamPrev := 46587000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 13 / 1000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 167 / 2000, 21 / 250, 21 / 250, 13 / 125],
        ds := [2267 / 100000000, 2023 / 10000000, 41151 / 100000000, 13717 / 25000000, 36579 / 50000000, 19509 / 20000000, 6503 / 5000000, 86707 / 50000000, 231219 / 100000000, 77073 / 25000000, 411057 / 100000000, 137019 / 25000000, 730769 / 100000000, 1503849 / 100000000],
        B' := 93399 / 100,
        cert := { m := 1867, r := 49 / 50, t := 6 }
      },
      closures := [
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((9, 7), .pdd (618000000) { m := 1881, r := 0, t := 1 } 941 0 0 1),
        ((9, 8), .pdd (106000000) { m := 1881, r := 0, t := 1 } 941 0 0 1),
        ((9, 9), .pdd (28200000) { m := 1881, r := 0, t := 1 } 941 0 0 1),
        ((9, 10), .pdd (10100000) { m := 1881, r := 0, t := 1 } 941 0 0 1),
        ((9, 11), .pdd (4490000) { m := 1881, r := 0, t := 1 } 941 0 0 1),
        ((11, 6), .pdd (32300000000) { m := 1881, r := 2 / 5, t := 2 } 941 1 28 100),
        ((11, 7), .pdd (2690000000) { m := 1881, r := 0, t := 1 } 941 0 0 1),
        ((11, 8), .pdd (460000000) { m := 1881, r := 0, t := 1 } 941 0 0 1),
        ((11, 9), .pdd (123000000) { m := 1881, r := 0, t := 1 } 941 0 0 1),
        ((14, 5), .pdd (13500000000000) { m := 1881, r := 11 / 25, t := 2 } 941 4 7 100),
        ((14, 6), .pdd (319000000000) { m := 1881, r := 0, t := 1 } 941 0 0 1)
      ]
    },
    {
      lamPrev := 23765000000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 3 / 400, 13 / 1000, 9 / 400, 61 / 2000, 83 / 2000, 1 / 20, 109 / 2000, 67 / 1000, 7 / 100, 21 / 250, 21 / 250, 187 / 2000, 43 / 400],
        ds := [3599 / 100000000, 9449 / 50000000, 9019 / 20000000, 13389 / 20000000, 89261 / 100000000, 23803 / 20000000, 158687 / 100000000, 211583 / 100000000, 282111 / 100000000, 376149 / 100000000, 501533 / 100000000, 668711 / 100000000, 178323 / 20000000, 1188821 / 100000000],
        B' := 91159 / 100,
        cert := { m := 1823, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 12), .pdd (32260) { m := 1867, r := 49 / 50, t := 6 } 934 1 1 100),
        ((4, 13), .pdd (19200) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((4, 14), .pdd (13000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (1610000) { m := 1867, r := 9 / 10, t := 2 } 934 0 0 1),
        ((6, 10), .pdd (613000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((6, 11), .pdd (285000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((6, 12), .pdd (153000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((6, 13), .pdd (90700) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((6, 14), .pdd (61300) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((7, 8), .pdd (12300000) { m := 1867, r := 9 / 10, t := 2 } 934 0 0 1),
        ((7, 9), .pdd (3560000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((7, 10), .pdd (1360000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((7, 11), .pdd (631000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((7, 12), .pdd (338000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((7, 13), .pdd (201000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((10, 6), .pdd (8390000000) { m := 1867, r := 9 / 10, t := 4 } 934 0 0 1),
        ((10, 7), .pdd (809000000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((10, 8), .pdd (153000000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((10, 9), .pdd (44300000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((10, 10), .pdd (16900000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((11, 6), .pdd (13200000000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((11, 7), .pdd (1270000000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((11, 8), .pdd (241000000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((11, 9), .pdd (69600000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((13, 5), .pdd (2550000000000) { m := 1867, r := 9 / 10, t := 2 } 934 0 0 1),
        ((13, 6), .pdd (74900000000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((13, 7), .pdd (7220000000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((14, 5), .pdd (3850000000000) { m := 1867, r := 0, t := 1 } 934 0 0 1),
        ((14, 6), .pdd (113000000000) { m := 1867, r := 0, t := 1 } 934 0 0 1)
      ]
    },
    {
      lamPrev := 2530100000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 21 / 2000, 33 / 2000, 29 / 1000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 89 / 1000, 421 / 4000, 43 / 400, 43 / 400],
        ds := [639 / 10000000, 3743 / 10000000, 4991 / 10000000, 1331 / 2000000, 4437 / 5000000, 1479 / 1250000, 15777 / 10000000, 5259 / 2500000, 1753 / 625000, 18699 / 5000000, 6233 / 1250000, 33243 / 5000000, 88649 / 10000000, 118199 / 10000000],
        B' := 22466 / 25,
        cert := { m := 1797, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 14), .pdd (1510) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 11), .pdd (9850) { m := 1823, r := 0, t := 1 } 912 1 4 10),
        ((4, 12), .pdd (6020) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((4, 13), .pdd (4000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((4, 14), .pdd (2960) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 10), .pdd (43800) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((5, 11), .pdd (23900) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((5, 12), .pdd (14600) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((5, 13), .pdd (9700) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((5, 14), .pdd (7190) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (222000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((6, 10), .pdd (104000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((6, 11), .pdd (56700) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((6, 12), .pdd (34600) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((6, 13), .pdd (23000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((6, 14), .pdd (17100) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((7, 8), .pdd (1330000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((7, 9), .pdd (500000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((7, 10), .pdd (234000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((7, 11), .pdd (128000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((7, 12), .pdd (78000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((7, 13), .pdd (51800) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((8, 7), .pdd (10700000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((8, 8), .pdd (2860000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((8, 9), .pdd (1070000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((8, 10), .pdd (502000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((8, 11), .pdd (274000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((8, 12), .pdd (167000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((9, 6), .pdd (138000000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((9, 7), .pdd (21700000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((9, 8), .pdd (5820000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((9, 9), .pdd (2180000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((9, 10), .pdd (1020000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((9, 11), .pdd (557000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((10, 6), .pdd (268000000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((10, 7), .pdd (41900000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((10, 8), .pdd (11200000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((10, 9), .pdd (4210000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((10, 10), .pdd (1970000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((11, 5), .pdd (9420000000) { m := 1823, r := 0, t := 1 } 912 1 41 100),
        ((11, 6), .pdd (573000000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((11, 7), .pdd (89800000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((11, 8), .pdd (24100000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((11, 9), .pdd (9020000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((12, 5), .pdd (13800000000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((12, 6), .pdd (839000000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((12, 7), .pdd (131000000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((12, 8), .pdd (35200000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((13, 5), .pdd (35500000000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((13, 6), .pdd (2160000000) { m := 1823, r := 0, t := 1 } 912 0 0 1),
        ((13, 7), .pdd (338000000) { m := 1823, r := 0, t := 1 } 912 0 0 1)
      ]
    },
    {
      lamPrev := 692950000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400, 261 / 2000],
        ds := [1209 / 10000000, 3199 / 10000000, 841 / 1250000, 8971 / 10000000, 5981 / 5000000, 319 / 200000, 21267 / 10000000, 7089 / 2500000, 2363 / 625000, 50411 / 10000000, 13443 / 2000000, 89621 / 10000000, 23899 / 2000000, 109469 / 5000000],
        B' := 42741 / 50,
        cert := { m := 1709, r := 16 / 25, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 13), .pdd (802) { m := 1797, r := 0, t := 1 } 899 0 0 1),
        ((3, 14), .pdd (628) { m := 1797, r := 0, t := 1 } 899 0 0 1),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 11), .pdd (4140) { m := 1797, r := 0, t := 1 } 899 0 0 1),
        ((4, 12), .pdd (2730) { m := 1797, r := 0, t := 1 } 899 0 0 1),
        ((4, 13), .pdd (1940) { m := 1797, r := 0, t := 1 } 899 0 0 1),
        ((4, 14), .pdd (1510) { m := 1797, r := 0, t := 1 } 899 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((11, 5), .pdd (980000000) { m := 1797, r := 0, t := 1 } 899 0 0 1),
        ((11, 6), .pdd (90800000) { m := 1797, r := 0, t := 1 } 899 0 0 1),
        ((11, 7), .pdd (18800000) { m := 1797, r := 0, t := 1 } 899 0 0 1),
        ((11, 8), .pdd (6170000) { m := 1797, r := 0, t := 1 } 899 0 0 1),
        ((11, 9), .pdd (2690000) { m := 1797, r := 0, t := 1 } 899 0 0 1),
        ((14, 4), .pdd (261000000000) { m := 1797, r := 1 / 5, t := 2 } 899 4 9 100),
        ((14, 5), .pdd (4770000000) { m := 1797, r := 0, t := 1 } 899 0 0 1),
        ((14, 6), .pdd (442000000) { m := 1797, r := 0, t := 1 } 899 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m1_i0_r5_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid1_twenty_W_G (some B_mid0_twenty_W_G) caps_20_w10_1 chain_20_G_m1_i0_r5 = true := by
  decide +kernel

def chain_20_G_m1_i0_r6 : WIntervalChainRat := {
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
        Rs := [1 / 420, 11 / 2000, 9 / 1000, 13 / 1000, 41 / 2000, 1 / 40, 67 / 2000, 39 / 1000, 89 / 2000, 109 / 2000, 109 / 2000, 67 / 1000, 13 / 168],
        ds := [2267 / 100000000, 9831 / 100000000, 20297 / 100000000, 8799 / 25000000, 5753 / 10000000, 76707 / 100000000, 25569 / 25000000, 8523 / 6250000, 2841 / 1562500, 242433 / 100000000, 80811 / 25000000, 129311 / 25000000, 689659 / 100000000],
        B' := 97553 / 100,
        cert := { m := 1951, r := 3 / 50, t := 2 }
      },
      closures := [
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 13), .pdd (2490000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((5, 14), .pdd (1310000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 12), .pdd (15200000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((6, 13), .pdd (7120000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((6, 14), .pdd (3760000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((7, 10), .pdd (263000000) { m := 1988, r := 0, t := 1 } 995 4 2 10),
        ((7, 11), .pdd (79500000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((7, 12), .pdd (31000000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((7, 13), .pdd (14500000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((8, 9), .pdd (2970000000) { m := 1988, r := 0, t := 1 } 995 4 2 10),
        ((8, 10), .pdd (664000000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((8, 11), .pdd (201000000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((8, 12), .pdd (78400000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((9, 9), .pdd (7350000000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((9, 10), .pdd (1640000000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((9, 11), .pdd (497000000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((10, 8), .pdd (91000000000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((10, 9), .pdd (13200000000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((10, 10), .pdd (2950000000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((11, 8), .pdd (315000000000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((11, 9), .pdd (45600000000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((12, 7), .pdd (6150000000000) { m := 1988, r := 0, t := 1 } 995 0 0 1),
        ((12, 8), .pdd (465000000000) { m := 1988, r := 0, t := 1 } 995 0 0 1)
      ]
    },
    {
      lamPrev := 1224400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 21 / 2000, 33 / 2000, 23 / 1000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 39 / 500],
        ds := [2267 / 100000000, 9831 / 100000000, 7999 / 25000000, 47389 / 100000000, 31593 / 50000000, 84249 / 100000000, 112333 / 100000000, 74889 / 50000000, 24963 / 12500000, 8321 / 3125000, 35503 / 10000000, 236687 / 50000000, 39871 / 6250000],
        B' := 96311 / 100,
        cert := { m := 1926, r := 11 / 50, t := 4 }
      },
      closures := [
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 14), .pdd (167000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 12), .pdd (1440000) { m := 1951, r := 0, t := 1 } 976 1 4 10),
        ((5, 13), .pdd (740000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((5, 14), .pdd (423000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 11), .pdd (7650000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((6, 12), .pdd (3330000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((6, 13), .pdd (1710000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((6, 14), .pdd (976000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((7, 10), .pdd (53600000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((7, 11), .pdd (18600000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((7, 12), .pdd (8080000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((7, 13), .pdd (4150000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((8, 9), .pdd (452000000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((8, 10), .pdd (119000000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((8, 11), .pdd (41300000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((8, 12), .pdd (18000000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((9, 8), .pdd (4740000000) { m := 1951, r := 0, t := 1 } 976 1 4 10),
        ((9, 9), .pdd (853000000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((9, 10), .pdd (226000000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((9, 11), .pdd (78100000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((11, 7), .pdd (250000000000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((11, 8), .pdd (25200000000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((11, 9), .pdd (4530000000) { m := 1951, r := 0, t := 1 } 976 0 0 1),
        ((13, 6), .pdd (34100000000000) { m := 1951, r := 0, t := 1 } 976 2 23 100),
        ((13, 7), .pdd (1360000000000) { m := 1951, r := 0, t := 1 } 976 0 0 1)
      ]
    },
    {
      lamPrev := 353400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 500, 21 / 2000, 33 / 2000, 1 / 40, 63 / 2000, 1 / 25, 89 / 2000, 109 / 2000, 8 / 125, 67 / 1000, 73 / 1000, 21 / 250],
        ds := [2267 / 100000000, 12131 / 100000000, 29697 / 100000000, 55257 / 100000000, 18419 / 25000000, 19647 / 20000000, 130981 / 100000000, 87321 / 50000000, 232857 / 100000000, 310477 / 100000000, 41397 / 10000000, 551961 / 100000000, 735949 / 100000000],
        B' := 1893 / 2,
        cert := { m := 1893, r := 0, t := 1 }
      },
      closures := [
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 12), .pdd (598000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((5, 13), .pdd (327000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((5, 14), .pdd (196000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 10), .pdd (8420000) { m := 1926, r := 0, t := 1 } 964 2 44 100),
        ((6, 11), .pdd (3190000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((6, 12), .pdd (1490000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((6, 13), .pdd (815000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((6, 14), .pdd (490000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((7, 9), .pdd (61100000) { m := 1926, r := 0, t := 1 } 964 4 22 100),
        ((7, 10), .pdd (18100000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((7, 11), .pdd (6840000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((7, 12), .pdd (3210000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((7, 13), .pdd (1750000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((10, 7), .pdd (23700000000) { m := 1926, r := 1 / 5, t := 2 } 964 32 278 10000),
        ((10, 8), .pdd (2900000000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((10, 9), .pdd (603000000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((10, 10), .pdd (178000000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((12, 6), .pdd (2850000000000) { m := 1926, r := 0, t := 1 } 964 8 11 100),
        ((12, 7), .pdd (148000000000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((12, 8), .pdd (18100000000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((13, 6), .pdd (4840000000000) { m := 1926, r := 0, t := 1 } 964 0 0 1),
        ((13, 7), .pdd (252000000000) { m := 1926, r := 0, t := 1 } 964 0 0 1)
      ]
    },
    {
      lamPrev := 67135000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 1 / 80, 41 / 2000, 59 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 3 / 50, 67 / 1000, 73 / 1000, 21 / 250, 21 / 250],
        ds := [2267 / 100000000, 2023 / 10000000, 9999 / 25000000, 54891 / 100000000, 18297 / 25000000, 19517 / 20000000, 65057 / 50000000, 86743 / 50000000, 46263 / 20000000, 308421 / 100000000, 411229 / 100000000, 274153 / 50000000, 29243 / 4000000],
        B' := 93907 / 100,
        cert := { m := 1878, r := 7 / 50, t := 2 }
      },
      closures := [
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 13), .pdd (44800) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((4, 14), .pdd (28800) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 11), .pdd (325000) { m := 1893, r := 0, t := 1 } 947 1 5 10),
        ((5, 12), .pdd (168000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((5, 13), .pdd (99400) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((5, 14), .pdd (64000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 10), .pdd (1810000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((6, 11), .pdd (773000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((6, 12), .pdd (399000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((6, 13), .pdd (236000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((6, 14), .pdd (152000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((7, 9), .pdd (12200000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((7, 10), .pdd (4190000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((7, 11), .pdd (1790000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((7, 12), .pdd (925000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((7, 13), .pdd (548000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((8, 8), .pdd (96100000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((8, 9), .pdd (24200000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((8, 10), .pdd (8320000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((8, 11), .pdd (3550000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((8, 12), .pdd (1840000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((9, 7), .pdd (1500000000) { m := 1893, r := 0, t := 1 } 947 2 25 100),
        ((9, 8), .pdd (236000000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((9, 9), .pdd (59600000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((9, 10), .pdd (20500000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((9, 11), .pdd (8740000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((10, 7), .pdd (3340000000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((10, 8), .pdd (528000000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((10, 9), .pdd (133000000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((10, 10), .pdd (45800000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((11, 6), .pdd (104000000000) { m := 1893, r := 0, t := 1 } 947 1 5 10),
        ((11, 7), .pdd (7730000000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((11, 8), .pdd (1220000000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((11, 9), .pdd (308000000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((12, 6), .pdd (182000000000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((12, 7), .pdd (13600000000) { m := 1893, r := 0, t := 1 } 947 0 0 1),
        ((12, 8), .pdd (2150000000) { m := 1893, r := 0, t := 1 } 947 0 0 1)
      ]
    },
    {
      lamPrev := 31945000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 400, 3 / 400, 13 / 1000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 21 / 250, 21 / 250],
        ds := [2499 / 100000000, 9999 / 50000000, 41151 / 100000000, 13717 / 25000000, 36579 / 50000000, 19509 / 20000000, 6503 / 5000000, 86707 / 50000000, 231219 / 100000000, 77073 / 25000000, 411057 / 100000000, 137019 / 25000000, 730769 / 100000000],
        B' := 93797 / 100,
        cert := { m := 1875, r := 47 / 50, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 11), .pdd (189000) { m := 1878, r := 0, t := 1 } 940 0 0 1),
        ((5, 12), .pdd (102000) { m := 1878, r := 0, t := 1 } 940 0 0 1),
        ((5, 13), .pdd (62700) { m := 1878, r := 0, t := 1 } 940 0 0 1),
        ((5, 14), .pdd (41700) { m := 1878, r := 0, t := 1 } 940 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((9, 7), .pdd (473000000) { m := 1878, r := 0, t := 1 } 940 1 9 10),
        ((9, 8), .pdd (83800000) { m := 1878, r := 0, t := 1 } 940 0 0 1),
        ((9, 9), .pdd (23000000) { m := 1878, r := 0, t := 1 } 940 0 0 1),
        ((9, 10), .pdd (8460000) { m := 1878, r := 0, t := 1 } 940 0 0 1),
        ((9, 11), .pdd (3810000) { m := 1878, r := 0, t := 1 } 940 0 0 1),
        ((11, 6), .pdd (23000000000) { m := 1878, r := 7 / 50, t := 2 } 940 32 29 1000),
        ((11, 7), .pdd (2010000000) { m := 1878, r := 0, t := 1 } 940 0 0 1),
        ((11, 8), .pdd (357000000) { m := 1878, r := 0, t := 1 } 940 0 0 1),
        ((11, 9), .pdd (98000000) { m := 1878, r := 0, t := 1 } 940 0 0 1)
      ]
    },
    {
      lamPrev := 28611000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 400, 3 / 400, 13 / 1000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 21 / 250, 169 / 2000],
        ds := [2499 / 100000000, 9999 / 50000000, 20823 / 50000000, 6941 / 12500000, 37019 / 50000000, 49359 / 50000000, 1053 / 800000, 175501 / 100000000, 117001 / 50000000, 312003 / 100000000, 104001 / 25000000, 554673 / 100000000, 184891 / 25000000],
        B' := 18733 / 20,
        cert := { m := 1873, r := 3 / 10, t := 4 }
      },
      closures := [
        ((13, 5), .pdd (6810000000000) { m := 1875, r := 9 / 10, t := 4 } 938 1 3 100),
        ((13, 6), .pdd (179000000000) { m := 1875, r := 0, t := 1 } 938 0 0 1),
        ((13, 7), .pdd (16100000000) { m := 1875, r := 0, t := 1 } 938 0 0 1)
      ]
    },
    {
      lamPrev := 25084000000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 3 / 400, 13 / 1000, 41 / 2000, 61 / 2000, 19 / 500, 23 / 500, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 21 / 250, 173 / 2000],
        ds := [3599 / 100000000, 9449 / 50000000, 5457 / 12500000, 58209 / 100000000, 77613 / 100000000, 20697 / 20000000, 6899 / 5000000, 91987 / 50000000, 245299 / 100000000, 163533 / 50000000, 54511 / 12500000, 581451 / 100000000, 775269 / 100000000],
        B' := 46419 / 50,
        cert := { m := 1856, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (2240000) { m := 1873, r := 0, t := 1 } 937 1 3 10),
        ((6, 10), .pdd (840000) { m := 1873, r := 0, t := 1 } 937 0 0 1),
        ((6, 11), .pdd (385000) { m := 1873, r := 0, t := 1 } 937 0 0 1),
        ((6, 12), .pdd (211000) { m := 1873, r := 0, t := 1 } 937 0 0 1),
        ((6, 13), .pdd (131000) { m := 1873, r := 0, t := 1 } 937 0 0 1),
        ((6, 14), .pdd (88000) { m := 1873, r := 0, t := 1 } 937 0 0 1),
        ((7, 8), .pdd (17900000) { m := 1873, r := 3 / 10, t := 2 } 937 2 17 100),
        ((7, 9), .pdd (5050000) { m := 1873, r := 0, t := 1 } 937 0 0 1),
        ((7, 10), .pdd (1900000) { m := 1873, r := 0, t := 1 } 937 0 0 1),
        ((7, 11), .pdd (870000) { m := 1873, r := 0, t := 1 } 937 0 0 1),
        ((7, 12), .pdd (477000) { m := 1873, r := 0, t := 1 } 937 0 0 1),
        ((7, 13), .pdd (296000) { m := 1873, r := 0, t := 1 } 937 0 0 1),
        ((13, 5), .pdd (4940000000000) { m := 1873, r := 3 / 10, t := 2 } 937 1 35 100),
        ((13, 6), .pdd (136000000000) { m := 1873, r := 0, t := 1 } 937 0 0 1),
        ((13, 7), .pdd (12500000000) { m := 1873, r := 0, t := 1 } 937 0 0 1)
      ]
    },
    {
      lamPrev := 10973000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 3 / 400, 7 / 500, 1 / 40, 4 / 125, 179 / 4000, 53 / 1000, 23 / 400, 67 / 1000, 19 / 250, 21 / 250, 21 / 250, 203 / 2000],
        ds := [4899 / 100000000, 8799 / 50000000, 55687 / 100000000, 297 / 400000, 99 / 100000, 33 / 25000, 176001 / 100000000, 58667 / 25000000, 312891 / 100000000, 417189 / 100000000, 556253 / 100000000, 741671 / 100000000, 129837 / 10000000],
        B' := 22413 / 25,
        cert := { m := 1793, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 14), .pdd (4330) { m := 1856, r := 0, t := 1 } 929 1 6 10),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 12), .pdd (19600) { m := 1856, r := 7 / 10, t := 2 } 929 2 3 10),
        ((4, 13), .pdd (12700) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((4, 14), .pdd (8830) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 10), .pdd (178000) { m := 1856, r := 0, t := 1 } 929 1 6 10),
        ((5, 11), .pdd (86700) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((5, 12), .pdd (49900) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((5, 13), .pdd (32300) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((5, 14), .pdd (22400) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (810000) { m := 1856, r := 0, t := 1 } 929 1 6 10),
        ((6, 10), .pdd (328000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((6, 11), .pdd (160000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((6, 12), .pdd (91800) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((6, 13), .pdd (59400) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((6, 14), .pdd (41300) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((7, 8), .pdd (5860000) { m := 1856, r := 0, t := 1 } 929 1 6 10),
        ((7, 9), .pdd (1820000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((7, 10), .pdd (738000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((7, 11), .pdd (359000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((7, 12), .pdd (207000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((7, 13), .pdd (134000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((8, 7), .pdd (73500000) { m := 1856, r := 7 / 10, t := 2 } 929 2 31 100),
        ((8, 8), .pdd (15400000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((8, 9), .pdd (4780000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((8, 10), .pdd (1930000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((8, 11), .pdd (941000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((8, 12), .pdd (541000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((10, 6), .pdd (2730000000) { m := 1856, r := 7 / 10, t := 2 } 929 4 155 1000),
        ((10, 7), .pdd (302000000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((10, 8), .pdd (63100000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((10, 9), .pdd (19600000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((10, 10), .pdd (7950000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((13, 5), .pdd (622000000000) { m := 1856, r := 7 / 10, t := 4 } 929 8 77 1000),
        ((13, 6), .pdd (22400000000) { m := 1856, r := 0, t := 1 } 929 0 0 1),
        ((13, 7), .pdd (2470000000) { m := 1856, r := 0, t := 1 } 929 0 0 1)
      ]
    },
    {
      lamPrev := 453300000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400],
        ds := [1209 / 10000000, 3199 / 10000000, 841 / 1250000, 8971 / 10000000, 5981 / 5000000, 319 / 200000, 21267 / 10000000, 7089 / 2500000, 2363 / 625000, 50411 / 10000000, 13443 / 2000000, 89621 / 10000000, 23899 / 2000000],
        B' := 86341 / 100,
        cert := { m := 1726, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 13), .pdd (744) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((3, 14), .pdd (590) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 11), .pdd (3410) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((4, 12), .pdd (2370) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((4, 13), .pdd (1790) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((4, 14), .pdd (1420) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 10), .pdd (13900) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((5, 11), .pdd (8480) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((5, 12), .pdd (5890) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((5, 13), .pdd (4460) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((5, 14), .pdd (3540) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((8, 7), .pdd (1910000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((8, 8), .pdd (653000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((8, 9), .pdd (294000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((8, 10), .pdd (159000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((8, 11), .pdd (97200) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((8, 12), .pdd (67500) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((9, 6), .pdd (17600000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((9, 7), .pdd (3880000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((9, 8), .pdd (1330000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((9, 9), .pdd (598000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((9, 10), .pdd (323000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((9, 11), .pdd (198000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((10, 6), .pdd (34000000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((10, 7), .pdd (7500000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((10, 8), .pdd (2570000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((10, 9), .pdd (1160000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((10, 10), .pdd (624000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((11, 5), .pdd (613000000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((11, 6), .pdd (62100000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((11, 7), .pdd (13700000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((11, 8), .pdd (4690000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((11, 9), .pdd (2110000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((12, 5), .pdd (1050000000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((12, 6), .pdd (107000000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((12, 7), .pdd (23500000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((12, 8), .pdd (8040000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((13, 5), .pdd (2700000000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((13, 6), .pdd (274000000) { m := 1793, r := 0, t := 1 } 897 0 0 1),
        ((13, 7), .pdd (60400000) { m := 1793, r := 0, t := 1 } 897 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m1_i0_r6_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid1_twenty_W_G (some B_mid0_twenty_W_G) caps_20_w10_1 chain_20_G_m1_i0_r6 = true := by
  decide +kernel

def chain_20_G_m1_i0_r7 : WIntervalChainRat := {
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
        Rs := [1 / 420, 11 / 2000, 21 / 2000, 33 / 2000, 23 / 1000, 61 / 2000, 37 / 1000, 89 / 2000, 13 / 250, 109 / 2000, 67 / 1000, 67 / 1000],
        ds := [2267 / 100000000, 9831 / 100000000, 7999 / 25000000, 47389 / 100000000, 31593 / 50000000, 84249 / 100000000, 112333 / 100000000, 74889 / 50000000, 24963 / 12500000, 8321 / 3125000, 35503 / 10000000, 236687 / 50000000],
        B' := 23604 / 25,
        cert := { m := 1888, r := 8 / 25, t := 4 }
      },
      closures := [
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 14), .pdd (190000) { m := 1954, r := 0, t := 1 } 978 1 7 10),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 12), .pdd (1680000) { m := 1954, r := 0, t := 1 } 978 1 7 10),
        ((5, 13), .pdd (853000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((5, 14), .pdd (482000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 11), .pdd (8830000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((6, 12), .pdd (3890000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((6, 13), .pdd (1970000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((6, 14), .pdd (1110000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((7, 10), .pdd (58800000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((7, 11), .pdd (21400000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((7, 12), .pdd (9440000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((7, 13), .pdd (4780000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((8, 9), .pdd (485000000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((8, 10), .pdd (131000000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((8, 11), .pdd (47700000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((8, 12), .pdd (21000000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((9, 8), .pdd (5980000000) { m := 1954, r := 1 / 2, t := 2 } 978 2 37 100),
        ((9, 9), .pdd (1060000000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((9, 10), .pdd (287000000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((9, 11), .pdd (105000000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((10, 8), .pdd (17500000000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((10, 9), .pdd (3120000000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((10, 10), .pdd (840000000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((11, 7), .pdd (276000000000) { m := 1954, r := 0, t := 1 } 978 1 7 10),
        ((11, 8), .pdd (27400000000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((11, 9), .pdd (4870000000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((12, 7), .pdd (901000000000) { m := 1954, r := 0, t := 1 } 978 0 0 1),
        ((12, 8), .pdd (89400000000) { m := 1954, r := 0, t := 1 } 978 0 0 1)
      ]
    },
    {
      lamPrev := 42835000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 13 / 1000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 61 / 1000, 67 / 1000, 149 / 2000, 21 / 250],
        ds := [2267 / 100000000, 2023 / 10000000, 9019 / 20000000, 9317 / 12500000, 49691 / 50000000, 13251 / 10000000, 176681 / 100000000, 9423 / 4000000, 3141 / 1000000, 1047 / 250000, 349 / 62500, 372267 / 50000000],
        B' := 3571 / 4,
        cert := { m := 1785, r := 1 / 2, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 13), .pdd (41400) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((4, 14), .pdd (26800) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 11), .pdd (272000) { m := 1888, r := 0, t := 1 } 945 1 8 10),
        ((5, 12), .pdd (145000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((5, 13), .pdd (86700) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((5, 14), .pdd (56200) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 10), .pdd (1480000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((6, 11), .pdd (685000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((6, 12), .pdd (367000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((6, 13), .pdd (219000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((6, 14), .pdd (142000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((7, 9), .pdd (9420000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((7, 10), .pdd (3430000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((7, 11), .pdd (1590000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((7, 12), .pdd (849000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((7, 13), .pdd (507000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((8, 8), .pdd (71600000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((8, 9), .pdd (18700000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((8, 10), .pdd (6800000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((8, 11), .pdd (3150000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((8, 12), .pdd (1690000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((9, 7), .pdd (1010000000) { m := 1888, r := 3 / 10, t := 2 } 945 16 52 1000),
        ((9, 8), .pdd (167000000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((9, 9), .pdd (43700000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((9, 10), .pdd (15900000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((9, 11), .pdd (7360000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((10, 7), .pdd (2380000000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((10, 8), .pdd (394000000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((10, 9), .pdd (103000000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((10, 10), .pdd (37400000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((11, 6), .pdd (63800000000) { m := 1888, r := 3 / 10, t := 2 } 945 16 52 1000),
        ((11, 7), .pdd (5080000000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((11, 8), .pdd (841000000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((11, 9), .pdd (220000000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((12, 6), .pdd (121000000000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((12, 7), .pdd (9670000000) { m := 1888, r := 0, t := 1 } 945 0 0 1),
        ((12, 8), .pdd (1600000000) { m := 1888, r := 0, t := 1 } 945 0 0 1)
      ]
    },
    {
      lamPrev := 250740000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 21 / 2000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000],
        ds := [1209 / 10000000, 3199 / 10000000, 2181 / 2500000, 727 / 625000, 1551 / 1000000, 20681 / 10000000, 1103 / 400000, 36767 / 10000000, 49023 / 10000000, 13073 / 2000000, 43577 / 5000000, 58103 / 5000000],
        B' := 82477 / 100,
        cert := { m := 1649, r := 27 / 50, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 12), .pdd (760) { m := 1785, r := 1 / 2, t := 4 } 893 4 62 1000),
        ((3, 13), .pdd (584) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((3, 14), .pdd (469) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 11), .pdd (2760) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((4, 12), .pdd (2000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((4, 13), .pdd (1540) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((4, 14), .pdd (1230) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 10), .pdd (10200) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((5, 11), .pdd (6850) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((5, 12), .pdd (4970) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((5, 13), .pdd (3820) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((5, 14), .pdd (3070) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (41800) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((6, 10), .pdd (24200) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((6, 11), .pdd (16200) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((6, 12), .pdd (11800) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((6, 13), .pdd (9060) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((6, 14), .pdd (7270) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((7, 8), .pdd (199000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((7, 9), .pdd (94200) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((7, 10), .pdd (54500) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((7, 11), .pdd (36600) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((7, 12), .pdd (26500) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((7, 13), .pdd (20400) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((8, 7), .pdd (1160000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((8, 8), .pdd (426000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((8, 9), .pdd (202000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((8, 10), .pdd (117000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((8, 11), .pdd (78500) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((8, 12), .pdd (56900) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((9, 6), .pdd (9720000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((9, 7), .pdd (2360000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((9, 8), .pdd (866000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((9, 9), .pdd (411000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((9, 10), .pdd (238000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((9, 11), .pdd (160000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((10, 6), .pdd (18800000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((10, 7), .pdd (4560000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((10, 8), .pdd (1670000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((10, 9), .pdd (794000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((10, 10), .pdd (459000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((11, 5), .pdd (293000000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((11, 6), .pdd (34300000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((11, 7), .pdd (8330000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((11, 8), .pdd (3060000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((11, 9), .pdd (1450000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((12, 5), .pdd (503000000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((12, 6), .pdd (58900000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((12, 7), .pdd (14300000) { m := 1785, r := 0, t := 1 } 893 0 0 1),
        ((12, 8), .pdd (5250000) { m := 1785, r := 0, t := 1 } 893 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m1_i0_r7_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid1_twenty_W_G (some B_mid0_twenty_W_G) caps_20_w10_1 chain_20_G_m1_i0_r7 = true := by
  decide +kernel

def chain_20_G_m1_i0_r8 : WIntervalChainRat := {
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
        Rs := [1 / 420, 3 / 400, 11 / 1000, 39 / 2000, 51 / 2000, 73 / 2000, 89 / 2000, 6 / 125, 109 / 2000, 67 / 1000, 67 / 1000],
        ds := [2267 / 100000000, 2471 / 12500000, 13179 / 50000000, 4049 / 6250000, 86379 / 100000000, 115173 / 100000000, 30713 / 20000000, 102377 / 50000000, 136503 / 50000000, 45501 / 12500000, 97069 / 20000000],
        B' := 4461 / 5,
        cert := { m := 1784, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 13), .pdd (89600) { m := 1912, r := 0, t := 1 } 957 1 7 10),
        ((4, 14), .pdd (55000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 11), .pdd (862000) { m := 1912, r := 0, t := 1 } 957 1 79 100),
        ((5, 12), .pdd (428000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((5, 13), .pdd (239000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((5, 14), .pdd (147000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 10), .pdd (3870000) { m := 1912, r := 0, t := 1 } 957 4 19 100),
        ((6, 11), .pdd (1630000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((6, 12), .pdd (811000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((6, 13), .pdd (454000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((6, 14), .pdd (279000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((7, 9), .pdd (25800000) { m := 1912, r := 0, t := 1 } 957 4 19 100),
        ((7, 10), .pdd (8720000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((7, 11), .pdd (3680000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((7, 12), .pdd (1830000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((7, 13), .pdd (1020000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((8, 8), .pdd (298000000) { m := 1912, r := 0, t := 1 } 957 2 39 100),
        ((8, 9), .pdd (73100000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((8, 10), .pdd (24700000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((8, 11), .pdd (10400000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((8, 12), .pdd (5170000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((9, 8), .pdd (696000000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((9, 9), .pdd (171000000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((9, 10), .pdd (57700000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((9, 11), .pdd (24300000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((10, 7), .pdd (8040000000) { m := 1912, r := 0, t := 1 } 957 1 7 10),
        ((10, 8), .pdd (1150000000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((10, 9), .pdd (282000000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((10, 10), .pdd (95200000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((11, 7), .pdd (25900000000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((11, 8), .pdd (3700000000) { m := 1912, r := 0, t := 1 } 957 0 0 1),
        ((11, 9), .pdd (907000000) { m := 1912, r := 0, t := 1 } 957 0 0 1)
      ]
    },
    {
      lamPrev := 190670000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 11 / 1000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000],
        ds := [1209 / 10000000, 3629 / 10000000, 4589 / 5000000, 6119 / 5000000, 8159 / 5000000, 10879 / 5000000, 29011 / 10000000, 19341 / 5000000, 6447 / 1250000, 2149 / 312500, 91691 / 10000000],
        B' := 40301 / 50,
        cert := { m := 1612, r := 1 / 25, t := 2 }
      },
      closures := [
        ((1, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 15), .pdd (177) { m := 1784, r := 2 / 5, t := 2 } 893 8 1 10),
        ((2, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 12), .pdd (776) { m := 1784, r := 0, t := 1 } 893 1 8 10),
        ((3, 13), .pdd (596) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((3, 14), .pdd (478) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 11), .pdd (2820) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((4, 12), .pdd (2040) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((4, 13), .pdd (1570) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((4, 14), .pdd (1260) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 10), .pdd (10500) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((5, 11), .pdd (7010) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((5, 12), .pdd (5070) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((5, 13), .pdd (3890) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((5, 14), .pdd (3120) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (41200) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((6, 10), .pdd (24800) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((6, 11), .pdd (16600) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((6, 12), .pdd (12000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((6, 13), .pdd (9240) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((6, 14), .pdd (7410) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((7, 8), .pdd (180000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((7, 9), .pdd (92800) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((7, 10), .pdd (55800) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((7, 11), .pdd (37400) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((7, 12), .pdd (27100) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((7, 13), .pdd (20800) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((8, 7), .pdd (1000000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((8, 8), .pdd (386000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((8, 9), .pdd (199000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((8, 10), .pdd (120000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((8, 11), .pdd (80300) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((8, 12), .pdd (58200) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((9, 6), .pdd (8180000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((9, 7), .pdd (2040000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((9, 8), .pdd (785000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((9, 9), .pdd (405000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((9, 10), .pdd (244000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((9, 11), .pdd (163000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((10, 6), .pdd (15800000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((10, 7), .pdd (3940000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((10, 8), .pdd (1520000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((10, 9), .pdd (782000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((10, 10), .pdd (471000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((11, 5), .pdd (238000000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((11, 6), .pdd (28900000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((11, 7), .pdd (7200000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((11, 8), .pdd (2770000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((11, 9), .pdd (1430000) { m := 1784, r := 0, t := 1 } 893 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m1_i0_r8_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid1_twenty_W_G (some B_mid0_twenty_W_G) caps_20_w10_1 chain_20_G_m1_i0_r8 = true := by
  decide +kernel

def chain_20_G_m1_i0_r9 : WIntervalChainRat := {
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
        Rs := [7 / 2000, 3 / 400, 3 / 200, 1 / 40, 4 / 125, 43 / 1000, 101 / 2000, 109 / 2000, 67 / 1000, 67 / 1000],
        ds := [4899 / 100000000, 8799 / 50000000, 13149 / 20000000, 4383 / 5000000, 1461 / 1250000, 155841 / 100000000, 207789 / 100000000, 277053 / 100000000, 73881 / 20000000, 24627 / 5000000],
        B' := 41687 / 50,
        cert := { m := 1667, r := 12 / 25, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 14), .pdd (5340) { m := 1862, r := 1 / 2, t := 2 } 932 4 18 100),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 12), .pdd (27400) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((4, 13), .pdd (17200) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((4, 14), .pdd (11700) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 10), .pdd (242000) { m := 1862, r := 1 / 2, t := 2 } 932 4 18 100),
        ((5, 11), .pdd (122000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((5, 12), .pdd (69500) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((5, 13), .pdd (43800) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((5, 14), .pdd (29800) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (1150000) { m := 1862, r := 0, t := 1 } 932 2 36 100),
        ((6, 10), .pdd (484000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((6, 11), .pdd (243000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((6, 12), .pdd (139000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((6, 13), .pdd (87700) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((6, 14), .pdd (59500) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((7, 8), .pdd (8270000) { m := 1862, r := 27 / 50, t := 2 } 932 16 456 10000),
        ((7, 9), .pdd (2690000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((7, 10), .pdd (1130000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((7, 11), .pdd (567000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((7, 12), .pdd (324000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((7, 13), .pdd (204000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((8, 8), .pdd (22400000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((8, 9), .pdd (7270000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((8, 10), .pdd (3050000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((8, 11), .pdd (1530000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((8, 12), .pdd (877000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((9, 7), .pdd (177000000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((9, 8), .pdd (38900000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((9, 9), .pdd (12600000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((9, 10), .pdd (5310000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((9, 11), .pdd (2670000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((10, 7), .pdd (559000000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((10, 8), .pdd (123000000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((10, 9), .pdd (40000000) { m := 1862, r := 0, t := 1 } 932 0 0 1),
        ((10, 10), .pdd (16800000) { m := 1862, r := 0, t := 1 } 932 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m1_i0_r9_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid1_twenty_W_G (some B_mid0_twenty_W_G) caps_20_w10_1 chain_20_G_m1_i0_r9 = true := by
  decide +kernel

def chain_20_G_m1_i0_r10 : WIntervalChainRat := {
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
        Rs := [11 / 2000, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800],
        ds := [1209 / 10000000, 3199 / 10000000, 10199 / 10000000, 13599 / 10000000, 4533 / 2500000, 1511 / 625000, 6447 / 2000000, 2149 / 500000, 57307 / 10000000],
        B' := 3141 / 4,
        cert := { m := 1570, r := 1 / 2, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 13), .pdd (5660) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((3, 14), .pdd (3840) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 11), .pdd (37900) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((4, 12), .pdd (21700) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((4, 13), .pdd (13700) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((4, 14), .pdd (9270) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 10), .pdd (187000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((5, 11), .pdd (94100) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((5, 12), .pdd (53900) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((5, 13), .pdd (34000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((5, 14), .pdd (23000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (1050000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((6, 10), .pdd (443000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((6, 11), .pdd (223000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((6, 12), .pdd (128000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((6, 13), .pdd (80600) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((6, 14), .pdd (54600) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((7, 8), .pdd (7150000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((7, 9), .pdd (2350000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((7, 10), .pdd (996000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((7, 11), .pdd (502000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((7, 12), .pdd (288000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((7, 13), .pdd (181000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((8, 7), .pdd (68100000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((8, 8), .pdd (15400000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((8, 9), .pdd (5050000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((8, 10), .pdd (2140000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((8, 11), .pdd (1080000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((8, 12), .pdd (618000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((9, 6), .pdd (1120000000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((9, 7), .pdd (138000000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((9, 8), .pdd (31200000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((9, 9), .pdd (10300000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((9, 10), .pdd (4350000) { m := 1842, r := 0, t := 1 } 922 0 0 1),
        ((9, 11), .pdd (2190000) { m := 1842, r := 0, t := 1 } 922 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m1_i0_r10_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid1_twenty_W_G (some B_mid0_twenty_W_G) caps_20_w10_1 chain_20_G_m1_i0_r10 = true := by
  decide +kernel

def chain_20_G_m1_i0_r11 : WIntervalChainRat := {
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
        Rs := [7 / 2000, 3 / 400, 13 / 1000, 47 / 2000, 61 / 2000, 39 / 1000, 91 / 2000, 109 / 2000],
        ds := [4899 / 100000000, 8799 / 50000000, 9019 / 20000000, 58099 / 50000000, 154931 / 100000000, 8263 / 4000000, 137717 / 50000000, 183623 / 50000000],
        B' := 1729 / 2,
        cert := { m := 1729, r := 0, t := 1 }
      },
      closures := [
        ((1, 19), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 12), .pdd (273000) { m := 1914, r := 0, t := 1 } 958 1 8 10),
        ((4, 13), .pdd (143000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((4, 14), .pdd (82700) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((4, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1768, r := 0, t := 1 }),
        ((5, 11), .pdd (1510000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((5, 12), .pdd (692000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((5, 13), .pdd (362000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((5, 14), .pdd (210000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((5, 15), .dmax { m := 1768, r := 0, t := 1 }),
        ((6, 9), .pdd (29400000) { m := 1914, r := 0, t := 1 } 958 2 4 10),
        ((6, 10), .pdd (8860000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((6, 11), .pdd (3410000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((6, 12), .pdd (1560000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((6, 13), .pdd (817000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((6, 14), .pdd (473000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((7, 8), .pdd (338000000) { m := 1914, r := 0, t := 1 } 958 4 205 1000),
        ((7, 9), .pdd (72000000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((7, 10), .pdd (21700000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((7, 11), .pdd (8350000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((7, 12), .pdd (3830000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((7, 13), .pdd (2000000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((8, 8), .pdd (708000000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((8, 9), .pdd (151000000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((8, 10), .pdd (45500000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((8, 11), .pdd (17500000) { m := 1914, r := 0, t := 1 } 958 0 0 1),
        ((8, 12), .pdd (8020000) { m := 1914, r := 0, t := 1 } 958 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m1_i0_r11_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid1_twenty_W_G (some B_mid0_twenty_W_G) caps_20_w10_1 chain_20_G_m1_i0_r11 = true := by
  decide +kernel

private def Wlo_20_G_m1 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_20_G_m1 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 10

private def capsOf_20_G_m1 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_20_w10_1

private def chainOf_20_G_m1 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_20_G_m1_i0_r5
  | _, 1 => chain_20_G_m1_i0_r6
  | _, 2 => chain_20_G_m1_i0_r7
  | _, 3 => chain_20_G_m1_i0_r8
  | _, 4 => chain_20_G_m1_i0_r9
  | _, 5 => chain_20_G_m1_i0_r10
  | _, _ => chain_20_G_m1_i0_r11

private def ivList_20_G_m1 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_twenty_W_G_m1
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 20 GenumCaps.genumCaps20)
    (hprime_divs : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_twenty_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 20 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_twenty_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_twenty_W_G primes_twenty_W_G
    823 1 5 100 modulus_twenty_W_G primes_twenty_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_twenty_W_G.toFinset, q) = NQ_twenty_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_twenty_W_G_eq.symm)
  have hdvd : 232792560 * NQ_twenty_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_20_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 20) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_twenty_W_G) (Q := primes_twenty_W_G.toFinset) (facs := facsBase20)
    (tab := GcdShiftGen.dmaxTable 20) (Mn := StagedCells.sharpM_20)
    (B_mid := B_mid1_twenty_W_G) (B_prior := (some B_mid0_twenty_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_20_ok hdvd GcdShiftGen.checkDmaxTable_20_ok sharpM_20_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_twenty_W_G_m0 hprev hgenum hprime_divs v hv hprim)
    ivList_20_G_m1 Wlo_20_G_m1 Whi_20_G_m1 capsOf_20_G_m1 (fun _ => Fin 7) chainOf_20_G_m1
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_20_G_m1], by norm_num [Wlo_20_G_m1]; linarith, by norm_num [Whi_20_G_m1]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_20 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_20_zero_4 a hra ha_le; omega
      · have hrow : effCapG_20 5 a ≤ 699 := effCapG_20_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_20_G_m1 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m1 iv ⟨0, by omega⟩).Dcell = 699 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 6 a ≤ 60980 := effCapG_20_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_20_G_m1 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m1 iv ⟨1, by omega⟩).Dcell = 60980 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 7 a ≤ 1158617 := effCapG_20_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_20_G_m1 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m1 iv ⟨2, by omega⟩).Dcell = 1158617 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 8 a ≤ 22013712 := effCapG_20_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_20_G_m1 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m1 iv ⟨3, by omega⟩).Dcell = 22013712 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 9 a ≤ 418260521 := effCapG_20_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_20_G_m1 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m1 iv ⟨4, by omega⟩).Dcell = 418260521 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 10 a ≤ 7946949897 := effCapG_20_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_20_G_m1 iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m1 iv ⟨5, by omega⟩).Dcell = 7946949897 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 11 a ≤ 116490258898219 := effCapG_20_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_20_G_m1 iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m1 iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_20_G_m1 iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_20_G_m1 iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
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
      · rw [show chainOf_20_G_m1 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_20_G_m1_i0_r5 from rfl]; dsimp only [chain_20_G_m1_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (65073 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m1 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_20_G_m1_i0_r6 from rfl]; dsimp only [chain_20_G_m1_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (10529 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m1 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_20_G_m1_i0_r7 from rfl]; dsimp only [chain_20_G_m1_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2122 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m1 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_20_G_m1_i0_r8 from rfl]; dsimp only [chain_20_G_m1_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (6819 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m1 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_20_G_m1_i0_r9 from rfl]; dsimp only [chain_20_G_m1_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (13643 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m1 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_20_G_m1_i0_r10 from rfl]; dsimp only [chain_20_G_m1_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (3361 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m1 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_20_G_m1_i0_r11 from rfl]; dsimp only [chain_20_G_m1_i0_r11]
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
        (by simpa [capsOf_20_G_m1, caps_20_w10_1] using hRle) (by simpa [capsOf_20_G_m1, caps_20_w10_1] using hcap_ne) s hs
      simpa [Whi_20_G_m1] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_20_G_m1_i0_r5_ok
      · exact chain_20_G_m1_i0_r6_ok
      · exact chain_20_G_m1_i0_r7_ok
      · exact chain_20_G_m1_i0_r8_ok
      · exact chain_20_G_m1_i0_r9_ok
      · exact chain_20_G_m1_i0_r10_ok
      · exact chain_20_G_m1_i0_r11_ok

def B_mid2_twenty_W_G : ℚ := 860

def chain_20_G_m2_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 37280000 / 21691,
  Dcell := 699,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000],
    B' := 24783 / 25,
    cert := { m := 1982, r := 16 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 7340900000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 1 / 126, 7 / 500, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 27 / 500, 109 / 2000, 67 / 1000, 67 / 1000, 33 / 400, 2 / 21],
        ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 47901 / 100000000, 15967 / 25000000, 42579 / 50000000, 22709 / 20000000, 75697 / 50000000, 201859 / 100000000, 134573 / 50000000, 179431 / 50000000, 478483 / 100000000, 392643 / 50000000, 130881 / 12500000],
        B' := 96867 / 100,
        cert := { m := 1937, r := 17 / 50, t := 4 }
      },
      closures := [
        ((4, 14), .pdd (141) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .pdd (146) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 13), .pdd (340) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (348) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 11), .pdd (694) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (664) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (643) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (657) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (1800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (1690) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (1610) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (1560) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (4390) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (4000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (3750) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (3590) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (9830) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (8540) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (7780) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (7300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (32400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (28200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (25700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (63000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (50700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (44100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (206000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (166000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (381000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (265000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 761770000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 21 / 2000, 33 / 2000, 1 / 40, 69 / 2000, 11 / 250, 1 / 20, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 9831 / 100000000, 7999 / 25000000, 13169 / 25000000, 14047 / 20000000, 93647 / 100000000, 124863 / 100000000, 41621 / 25000000, 221979 / 100000000, 73993 / 25000000, 39463 / 10000000, 263087 / 50000000, 350783 / 50000000, 467711 / 50000000],
        B' := 19051 / 20,
        cert := { m := 1905, r := 1 / 10, t := 2 }
      },
      closures := [
        ((2, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 16), .pdd (73) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 14), .pdd (198) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 12), .pdd (481) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (443) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (433) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 10), .pdd (1260) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (1100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (992) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (913) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (894) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (3110) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (2600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (2270) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (2040) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (1880) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (9820) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (7650) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (6380) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (5570) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (5010) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (25700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (20000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (16700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (14600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (60800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (42400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (33000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (27600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (429000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (247000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (173000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (1310000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (758000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 152030000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 11 / 1000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 33 / 500, 67 / 1000, 83 / 1000, 21 / 250, 171 / 2000, 43 / 400],
        ds := [2267 / 100000000, 9831 / 100000000, 4537 / 12500000, 28597 / 50000000, 76259 / 100000000, 101679 / 100000000, 135573 / 100000000, 36153 / 20000000, 241021 / 100000000, 160681 / 50000000, 428483 / 100000000, 571311 / 100000000, 761749 / 100000000, 169823 / 10000000],
        B' := 9371 / 10,
        cert := { m := 1874, r := 1 / 5, t := 2 }
      },
      closures := [
        ((3, 15), .pdd (101) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 13), .pdd (230) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (219) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 11), .pdd (630) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (543) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (482) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (458) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 10), .pdd (1920) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (1590) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (1370) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (1220) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (1150) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (5670) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (4440) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (3680) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (3180) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (2820) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (15600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (11200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (8810) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (7310) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (6300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (45100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (28500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (20500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (16100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (13300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (381000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (192000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (121000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (87300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 5), .pdd (9360000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (3110000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (1570000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 5), .pdd (9410000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 6), .pdd (3120000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 32415000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 500, 13 / 1000, 23 / 1000, 31 / 1000, 11 / 250, 53 / 1000, 29 / 500, 67 / 1000, 157 / 2000, 21 / 250, 169 / 2000, 43 / 400, 43 / 400],
        ds := [2267 / 100000000, 12131 / 100000000, 50241 / 100000000, 66989 / 100000000, 89319 / 100000000, 29773 / 25000000, 15879 / 10000000, 5293 / 2500000, 141147 / 50000000, 376393 / 100000000, 250929 / 50000000, 83643 / 12500000, 892193 / 100000000, 1189591 / 100000000],
        B' := 1839 / 2,
        cert := { m := 1839, r := 0, t := 1 }
      },
      closures := [
        ((2, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 15), .pdd (122) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 12), .pdd (347) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (297) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (274) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 10), .pdd (1270) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (1000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (829) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (711) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (655) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 9), .pdd (3100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (2290) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (1810) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (1490) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (1280) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (1180) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 8), .pdd (10100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (6740) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (4970) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (3920) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (3250) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (2780) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 7), .pdd (45000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (25800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (17200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (12700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (10000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (8310) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (93200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (53400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (35700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (26300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (20800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 6), .pdd (382000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (169000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (97000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (64800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (47800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (896000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (397000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (227000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (152000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 5), .pdd (9530000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (2640000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (1170000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (670000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 5), .pdd (9740000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (2700000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (1200000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 5576500000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 33 / 2000, 13 / 500, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 7 / 80, 421 / 4000, 43 / 400, 43 / 400],
        ds := [2267 / 100000000, 2023 / 10000000, 50153 / 100000000, 66871 / 100000000, 44581 / 50000000, 118883 / 100000000, 158511 / 100000000, 211349 / 100000000, 281799 / 100000000, 93933 / 25000000, 31311 / 6250000, 10437 / 1562500, 57 / 6400, 19 / 1600],
        B' := 91459 / 100,
        cert := { m := 1829, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 14), .pdd (156) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .pdd (143) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 11), .pdd (617) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 12), .pdd (488) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (402) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (358) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 10), .pdd (1720) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (1290) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (1020) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (838) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (746) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 9), .pdd (5930) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (4090) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (3050) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (2410) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (1990) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (1770) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 7), .pdd (91100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (46800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (28700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (19800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (14700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (11600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 6), .pdd (484000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (185000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (95000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (58300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (40200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (30000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 6), .pdd (935000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (358000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (184000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (113000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (77600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 5), .pdd (9470000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (2140000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (818000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (420000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (257000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 5), .pdd (13000000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (2930000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (1120000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (576000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 3415300000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 400, 3 / 400, 33 / 2000, 29 / 1000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400, 43 / 400],
        ds := [2499 / 100000000, 9999 / 50000000, 50153 / 100000000, 66871 / 100000000, 44581 / 50000000, 118883 / 100000000, 158511 / 100000000, 211349 / 100000000, 281799 / 100000000, 93933 / 25000000, 31311 / 6250000, 10437 / 1562500, 57 / 6400, 19 / 1600],
        B' := 91373 / 100,
        cert := { m := 1827, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 11), .pdd (619) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 12), .pdd (483) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (394) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (347) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((11, 5), .pdd (10700000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (2270000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (835000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (416000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (249000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 3134100000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 400, 3 / 400, 33 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400, 217 / 2000],
        ds := [2499 / 100000000, 9999 / 50000000, 10219 / 20000000, 68127 / 100000000, 90837 / 100000000, 30279 / 25000000, 10093 / 6250000, 107659 / 50000000, 287091 / 100000000, 95697 / 25000000, 102077 / 20000000, 340257 / 50000000, 907353 / 100000000, 241961 / 20000000],
        B' := 1823 / 2,
        cert := { m := 1823, r := 0, t := 1 }
      },
      closures := [
        ((4, 11), .pdd (622) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 12), .pdd (484) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (393) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (346) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((14, 4), .pdd (2010000000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 5), .pdd (136000000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 6), .pdd (28700000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 2507000000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 3 / 400, 17 / 1000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400, 113 / 1000],
        ds := [3599 / 100000000, 9449 / 50000000, 27721 / 50000000, 73923 / 100000000, 19713 / 20000000, 6571 / 5000000, 175227 / 100000000, 233637 / 100000000, 77879 / 25000000, 83071 / 20000000, 553807 / 100000000, 73841 / 10000000, 984547 / 100000000, 131273 / 10000000],
        B' := 44931 / 50,
        cert := { m := 1797, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 13), .pdd (211) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 14), .pdd (185) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .pdd (167) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((14, 4), .pdd (2000000000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 5), .pdd (130000000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 6), .pdd (26800000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 691460000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 1 / 100, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 231 / 2000, 17 / 125],
        ds := [4899 / 100000000, 4387 / 12500000, 77839 / 100000000, 51893 / 50000000, 69191 / 50000000, 18451 / 10000000, 123007 / 50000000, 328019 / 100000000, 437359 / 100000000, 291573 / 50000000, 97191 / 12500000, 32397 / 3125000, 1382273 / 100000000, 2062093 / 100000000],
        B' := 84751 / 100,
        cert := { m := 1695, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 19), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 16), .pdd (731 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((2, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 13), .pdd (245) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 14), .pdd (210) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((13, 4), .pdd (2000000000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 5), .pdd (104000000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (18400000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (5910000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 4), .pdd (2490000000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 5), .pdd (130000000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((14, 6), .pdd (22900000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m2_i0_r5_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid2_twenty_W_G (some B_mid1_twenty_W_G) caps_20_w10_1 chain_20_G_m2_i0_r5 = true := by
  decide +kernel

def chain_20_G_m2_i0_r6 : WIntervalChainRat := {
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
        Rs := [1 / 420, 2 / 399, 1 / 126, 27 / 2000, 41 / 2000, 3 / 100, 37 / 1000, 89 / 2000, 101 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 31 / 400],
        ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 47281 / 100000000, 31521 / 50000000, 84057 / 100000000, 112077 / 100000000, 37359 / 25000000, 199249 / 100000000, 132833 / 50000000, 177111 / 50000000, 59037 / 12500000, 629729 / 100000000],
        B' := 48663 / 50,
        cert := { m := 1946, r := 13 / 25, t := 4 }
      },
      closures := [
        ((4, 14), .pdd (145) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .pdd (150) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 13), .pdd (328) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (339) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 11), .pdd (620) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (621) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (641) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (662) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (1530) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (1450) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (1460) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (1500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (3670) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (3400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (3240) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (3240) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (9900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (8810) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (8170) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (7780) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (26500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (23500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (21800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (50000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (41400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (36800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (163000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (135000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (386000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (279000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 975560000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 19 / 2000, 33 / 2000, 1 / 40, 31 / 1000, 1 / 25, 91 / 2000, 109 / 2000, 133 / 2000, 67 / 1000, 79 / 1000, 21 / 250],
        ds := [2267 / 100000000, 7781 / 100000000, 26047 / 100000000, 6927 / 12500000, 73889 / 100000000, 98519 / 100000000, 131359 / 100000000, 87573 / 50000000, 233529 / 100000000, 77843 / 25000000, 415163 / 100000000, 553551 / 100000000, 184517 / 25000000],
        B' := 23799 / 25,
        cert := { m := 1903, r := 23 / 25, t := 6 }
      },
      closures := [
        ((3, 16), .pdd (381 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 14), .pdd (184) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .pdd (184) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 12), .pdd (413) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (407) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (404) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 10), .pdd (1260) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (1130) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (1070) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (1050) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (1040) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (3070) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (2620) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (2340) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (2210) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (2180) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (9670) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (7770) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (6650) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (5920) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (5610) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (19400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (15600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (13400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (11900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (45400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (32900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (26500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (22600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (382000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (233000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (169000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (906000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (551000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 115950000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 23 / 2000, 41 / 2000, 3 / 100, 37 / 1000, 89 / 2000, 109 / 2000, 13 / 200, 67 / 1000, 163 / 2000, 21 / 250, 21 / 250],
        ds := [2267 / 100000000, 9831 / 100000000, 8159 / 20000000, 27541 / 50000000, 73443 / 100000000, 3917 / 4000000, 130567 / 100000000, 17409 / 10000000, 5803 / 2500000, 154747 / 50000000, 412659 / 100000000, 550213 / 100000000, 366809 / 50000000],
        B' := 47287 / 50,
        cert := { m := 1891, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 15), .pdd (102) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 13), .pdd (243) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (232) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 11), .pdd (624) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (559) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (525) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 10), .pdd (1840) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (1530) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (1370) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (1290) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (1220) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (5410) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (4260) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (3540) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (3170) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (2980) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (14800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (10700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (8450) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (7030) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (6300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (44600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (28300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (20500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (16200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (13500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (128000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (81500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (59000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (46500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (381000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (194000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (123000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (89300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (1020000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (521000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (331000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 62247000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 13 / 1000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 21 / 250, 23 / 250],
        ds := [2267 / 100000000, 9831 / 100000000, 49581 / 100000000, 66109 / 100000000, 44073 / 50000000, 14691 / 12500000, 31341 / 20000000, 10447 / 5000000, 278587 / 100000000, 7429 / 2000000, 495267 / 100000000, 660357 / 100000000, 880477 / 100000000],
        B' := 46277 / 50,
        cert := { m := 1851, r := 2 / 25, t := 2 }
      },
      closures := [
        ((3, 15), .pdd (104) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 11), .pdd (739) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (651) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (602) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (567) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((9, 7), .pdd (55300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (33800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (23800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (18300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (14900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (487000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (236000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (144000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (101000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 5), .pdd (9530000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (2980000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (1440000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 8258800000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 67 / 1000, 163 / 2000, 21 / 250, 199 / 2000, 43 / 400],
        ds := [2267 / 100000000, 2023 / 10000000, 8451 / 12500000, 2817 / 3125000, 120193 / 100000000, 80129 / 50000000, 106839 / 50000000, 56981 / 20000000, 189937 / 50000000, 506499 / 100000000, 675333 / 100000000, 225111 / 25000000, 75037 / 6250000],
        B' := 88421 / 100,
        cert := { m := 1768, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 14), .pdd (140) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .pdd (129) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 12), .pdd (424) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (375) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (340) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 10), .pdd (1310) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (1000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (837) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (740) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (670) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 9), .pdd (4370) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (3110) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (2380) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (1990) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (1760) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (1590) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 8), .pdd (15500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (9850) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (6990) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (5350) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (4470) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (3950) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 7), .pdd (61600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (33200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (21100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (15000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (11500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (9590) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 6), .pdd (592000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (242000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (130000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (83100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (59000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 5), .pdd (9500000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (2350000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (959000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (517000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 5), .pdd (19300000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (4770000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (1950000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 132460000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 13 / 1000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000],
        ds := [1209 / 10000000, 5549 / 10000000, 1659 / 2000000, 11061 / 10000000, 3687 / 2500000, 1229 / 625000, 26219 / 10000000, 34959 / 10000000, 11653 / 2500000, 1243 / 200000, 82867 / 10000000, 11049 / 1000000, 3683 / 250000],
        B' := 20872 / 25,
        cert := { m := 1669, r := 19 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 15), .pdd (491 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((2, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 12), .pdd (427) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 13), .pdd (344) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 14), .pdd (288) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 11), .pdd (1500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 12), .pdd (1120) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (905) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (757) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((9, 6), .pdd (3410000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (988000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (411000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (214000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (130000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (87000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 5), .pdd (78900000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (12000000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (3490000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (1450000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (757000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 5), .pdd (135000000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (20700000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (5980000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (2490000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 4), .pdd (5150000000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 5), .pdd (215000000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 6), .pdd (32800000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((13, 7), .pdd (9510000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m2_i0_r6_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid2_twenty_W_G (some B_mid1_twenty_W_G) caps_20_w10_1 chain_20_G_m2_i0_r6 = true := by
  decide +kernel

def chain_20_G_m2_i0_r7 : WIntervalChainRat := {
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
        Rs := [1 / 420, 2 / 399, 19 / 2000, 33 / 2000, 1 / 40, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 123 / 2000, 67 / 1000, 73 / 1000],
        ds := [2267 / 100000000, 7781 / 100000000, 26047 / 100000000, 56697 / 100000000, 75597 / 100000000, 25199 / 25000000, 26879 / 20000000, 89597 / 50000000, 119463 / 50000000, 318569 / 100000000, 424759 / 100000000, 283173 / 50000000],
        B' := 93241 / 100,
        cert := { m := 1864, r := 41 / 50, t := 6 }
      },
      closures := [
        ((3, 16), .pdd (363 / 5) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 14), .pdd (175) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .pdd (175) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 12), .pdd (388) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (383) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (382) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 11), .pdd (1060) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (1040) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (1020) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (1020) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (2670) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (2570) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (2510) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (2490) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (6610) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (5950) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (5720) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (5600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (15100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (12500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (11200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (10800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (44700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (33600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (27800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (25000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (107000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (80200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (66300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (381000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (243000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (183000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 13237000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 29 / 2000, 1 / 40, 4 / 125, 179 / 4000, 53 / 1000, 59 / 1000, 67 / 1000, 2 / 25, 21 / 250, 43 / 500],
        ds := [2267 / 100000000, 2023 / 10000000, 7299 / 12500000, 2433 / 3125000, 103809 / 100000000, 34603 / 25000000, 3691 / 2000000, 246067 / 100000000, 32809 / 10000000, 218727 / 50000000, 72909 / 12500000, 24303 / 3125000],
        B' := 22156 / 25,
        cert := { m := 1772, r := 12 / 25, t := 6 }
      },
      closures := [
        ((2, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 14), .pdd (142) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .pdd (132) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 12), .pdd (366) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (327) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (299) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 10), .pdd (1280) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (1070) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (931) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (833) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (761) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 9), .pdd (3130) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (2360) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (1970) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (1710) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (1530) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (1400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 8), .pdd (10600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (7040) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (5320) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (4440) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (3850) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (3450) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 7), .pdd (45400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (25800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (17200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (13000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (10800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (9400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (98600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (56100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (37300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (28200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (23500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 6), .pdd (382000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (168000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (95400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (63400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (47900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (957000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (420000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (239000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (159000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 5), .pdd (9570000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (2620000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (1150000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (654000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 130820000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 1 / 80, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000],
        ds := [999 / 10000000, 5249 / 10000000, 8687 / 10000000, 11583 / 10000000, 3089 / 2000000, 10297 / 5000000, 27459 / 10000000, 36613 / 10000000, 24409 / 5000000, 65091 / 10000000, 21697 / 2500000, 57859 / 5000000],
        B' := 41107 / 50,
        cert := { m := 1644, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 15), .pdd (100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((2, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 12), .pdd (425) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 13), .pdd (342) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 14), .pdd (286) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 11), .pdd (1450) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 12), .pdd (1120) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (753) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 10), .pdd (5010) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (3610) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (2780) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (2240) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (1870) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((8, 7), .pdd (402000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (171000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (91000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (57500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (41400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (31800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 6), .pdd (2730000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (818000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (348000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (185000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (117000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (84100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 6), .pdd (5290000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (1580000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (674000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (358000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (226000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 5), .pdd (60500000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (9650000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (2890000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (1230000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (653000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 5), .pdd (104000000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 6), .pdd (16600000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 7), .pdd (4950000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((12, 8), .pdd (2110000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m2_i0_r7_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid2_twenty_W_G (some B_mid1_twenty_W_G) caps_20_w10_1 chain_20_G_m2_i0_r7 = true := by
  decide +kernel

def chain_20_G_m2_i0_r8 : WIntervalChainRat := {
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
        Rs := [1 / 420, 11 / 2000, 23 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 23 / 400, 67 / 1000, 29 / 400],
        ds := [2267 / 100000000, 9831 / 100000000, 8159 / 20000000, 37999 / 50000000, 101331 / 100000000, 33777 / 25000000, 11259 / 6250000, 3753 / 1562500, 320257 / 100000000, 42701 / 10000000, 569347 / 100000000],
        B' := 17641 / 20,
        cert := { m := 1764, r := 1 / 10, t := 2 }
      },
      closures := [
        ((2, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 15), .pdd (101) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 13), .pdd (239) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (228) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 11), .pdd (615) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (566) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (532) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (507) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 10), .pdd (1630) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (1460) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (1350) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (1260) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (1210) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (4410) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (3790) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (3390) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (3120) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (2930) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (10900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (8750) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (7510) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (6720) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (6190) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (44600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (30600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (24600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (21100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (18900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (87100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (59700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (48100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (41300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 6), .pdd (380000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 7), .pdd (207000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 8), .pdd (142000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((11, 9), .pdd (114000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 69075000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 13 / 1000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000],
        ds := [1209 / 10000000, 5549 / 10000000, 4563 / 5000000, 12169 / 10000000, 8113 / 5000000, 4327 / 2000000, 28847 / 10000000, 38463 / 10000000, 12821 / 2500000, 68379 / 10000000, 22793 / 2500000],
        B' := 20057 / 25,
        cert := { m := 1604, r := 14 / 25, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 15), .pdd (981 / 10) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((2, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 12), .pdd (426) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((3, 13), .pdd (344) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((3, 14), .pdd (288) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((3, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 11), .pdd (1460) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((4, 12), .pdd (1120) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((4, 13), .pdd (904) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((4, 14), .pdd (756) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 10), .pdd (5030) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((5, 11), .pdd (3620) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((5, 12), .pdd (2790) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((5, 13), .pdd (2250) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((5, 14), .pdd (1880) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 9), .pdd (18100) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((6, 10), .pdd (11900) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((6, 11), .pdd (8590) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((6, 12), .pdd (6610) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((6, 13), .pdd (5330) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((6, 14), .pdd (4460) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((7, 8), .pdd (70100) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((7, 9), .pdd (40700) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((7, 10), .pdd (26800) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((7, 11), .pdd (19300) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((7, 12), .pdd (14900) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((7, 13), .pdd (12000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((8, 7), .pdd (334000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((8, 8), .pdd (150000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((8, 9), .pdd (87300) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((8, 10), .pdd (57600) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((8, 11), .pdd (41500) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((8, 12), .pdd (31900) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((9, 6), .pdd (2190000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((9, 7), .pdd (679000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((9, 8), .pdd (306000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((9, 9), .pdd (177000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((9, 10), .pdd (117000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((9, 11), .pdd (84400) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((10, 6), .pdd (4230000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((10, 7), .pdd (1310000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((10, 8), .pdd (591000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((10, 9), .pdd (343000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((10, 10), .pdd (226000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((11, 5), .pdd (45700000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((11, 6), .pdd (7720000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((11, 7), .pdd (2400000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((11, 8), .pdd (1080000) { m := 1764, r := 0, t := 1 } 883 0 0 1),
        ((11, 9), .pdd (626000) { m := 1764, r := 0, t := 1 } 883 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m2_i0_r8_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid2_twenty_W_G (some B_mid1_twenty_W_G) caps_20_w10_1 chain_20_G_m2_i0_r8 = true := by
  decide +kernel

def chain_20_G_m2_i0_r9 : WIntervalChainRat := {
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
        Rs := [1 / 420, 3 / 400, 33 / 2000, 1 / 40, 71 / 2000, 179 / 4000, 53 / 1000, 119 / 2000, 67 / 1000, 39 / 500],
        ds := [2267 / 100000000, 2023 / 10000000, 86391 / 100000000, 59679 / 50000000, 19893 / 12500000, 212193 / 100000000, 70731 / 25000000, 23577 / 6250000, 7859 / 1562500, 134127 / 20000000],
        B' := 20393 / 25,
        cert := { m := 1631, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 14), .pdd (1397 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .pdd (129) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 12), .pdd (422) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (373) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (338) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 10), .pdd (1270) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (1040) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (895) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (791) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (717) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 9), .pdd (3620) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (2800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (2300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (1970) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (1750) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (1580) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 8), .pdd (11500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (8160) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (6310) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (5180) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (4440) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (3930) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 7), .pdd (44700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (27500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (19400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (15000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (12300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (10600) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (99300) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (61100) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (43200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (33400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (27400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 6), .pdd (379000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 7), .pdd (184000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 8), .pdd (113000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 9), .pdd (80200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((10, 10), .pdd (62000) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m2_i0_r9_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid2_twenty_W_G (some B_mid1_twenty_W_G) caps_20_w10_1 chain_20_G_m2_i0_r9 = true := by
  decide +kernel

def chain_20_G_m2_i0_r10 : WIntervalChainRat := {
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
        Rs := [7 / 2000, 21 / 2000, 41 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800],
        ds := [4899 / 100000000, 9799 / 25000000, 50997 / 50000000, 135993 / 100000000, 7253 / 4000000, 241767 / 100000000, 80589 / 25000000, 26863 / 6250000, 286539 / 50000000],
        B' := 3169 / 4,
        cert := { m := 1584, r := 1 / 2, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 16), .pdd (791 / 10) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((2, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 13), .pdd (279) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 14), .pdd (239) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 11), .pdd (1030) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 12), .pdd (816) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (674) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (576) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 10), .pdd (3440) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (2570) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (2030) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (1680) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (1430) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 9), .pdd (11900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (8170) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (6090) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (4810) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (3980) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (3400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 8), .pdd (43900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (26800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (18400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (13700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (10800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (8950) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 7), .pdd (185000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (94200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (57400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (39400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (29400) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (23200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 6), .pdd (1000000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 7), .pdd (377000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 8), .pdd (192000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 9), .pdd (117000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 10), .pdd (80200) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((9, 11), .pdd (59800) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m2_i0_r10_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid2_twenty_W_G (some B_mid1_twenty_W_G) caps_20_w10_1 chain_20_G_m2_i0_r10 = true := by
  decide +kernel

def chain_20_G_m2_i0_r11 : WIntervalChainRat := {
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
        Rs := [1 / 420, 3 / 400, 31 / 2000, 1 / 40, 69 / 2000, 179 / 4000, 53 / 1000, 23 / 400],
        ds := [2267 / 100000000, 2023 / 10000000, 9199 / 12500000, 6359 / 5000000, 84787 / 50000000, 226099 / 100000000, 150733 / 50000000, 80391 / 20000000],
        B' := 4307 / 5,
        cert := { m := 1722, r := 4 / 5, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 14), .pdd (143) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 15), .pdd (132) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 12), .pdd (401) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 13), .pdd (356) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 14), .pdd (324) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 10), .pdd (1260) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 11), .pdd (1040) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 12), .pdd (894) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 13), .pdd (794) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 14), .pdd (722) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((6, 9), .pdd (3390) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 10), .pdd (2640) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 11), .pdd (2180) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 12), .pdd (1880) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 13), .pdd (1670) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((6, 14), .pdd (1510) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 8), .pdd (10700) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 9), .pdd (7620) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 10), .pdd (5930) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 11), .pdd (4900) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 12), .pdd (4220) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((7, 13), .pdd (3750) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 7), .pdd (45000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 8), .pdd (28000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 9), .pdd (20000) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 10), .pdd (15500) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 11), .pdd (12800) { m := 1768, r := 0, t := 1 } 884 0 0 1),
        ((8, 12), .pdd (11100) { m := 1768, r := 0, t := 1 } 884 0 0 1)
      ]
    },
    {
      lamPrev := 584150000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000],
        ds := [2249 / 10000000, 6451 / 10000000, 10377 / 10000000, 13837 / 10000000, 369 / 200000, 123 / 50000, 32801 / 10000000, 8747 / 2000000],
        B' := 4096 / 5,
        cert := { m := 1638, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 14), .pdd (69) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((2, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 12), .pdd (263) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((3, 13), .pdd (220) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((3, 14), .pdd (190) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((3, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 11), .pdd (856) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((4, 12), .pdd (691) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((4, 13), .pdd (580) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((4, 14), .pdd (500) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((4, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1720, r := 0, t := 1 }),
        ((5, 10), .pdd (2770) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((5, 11), .pdd (2130) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((5, 12), .pdd (1720) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((5, 13), .pdd (1440) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((5, 14), .pdd (1240) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((5, 15), .dmax { m := 1720, r := 0, t := 1 }),
        ((8, 7), .pdd (123000) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((8, 8), .pdd (68500) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((8, 9), .pdd (44400) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((8, 10), .pdd (31800) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((8, 11), .pdd (24400) { m := 1722, r := 0, t := 1 } 862 0 0 1),
        ((8, 12), .pdd (19700) { m := 1722, r := 0, t := 1 } 862 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m2_i0_r11_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid2_twenty_W_G (some B_mid1_twenty_W_G) caps_20_w10_1 chain_20_G_m2_i0_r11 = true := by
  decide +kernel

private def Wlo_20_G_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_20_G_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 10

private def capsOf_20_G_m2 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_20_w10_1

private def chainOf_20_G_m2 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_20_G_m2_i0_r5
  | _, 1 => chain_20_G_m2_i0_r6
  | _, 2 => chain_20_G_m2_i0_r7
  | _, 3 => chain_20_G_m2_i0_r8
  | _, 4 => chain_20_G_m2_i0_r9
  | _, 5 => chain_20_G_m2_i0_r10
  | _, _ => chain_20_G_m2_i0_r11

private def ivList_20_G_m2 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_twenty_W_G_m2
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 20 GenumCaps.genumCaps20)
    (hprime_divs : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_twenty_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 20 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_twenty_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_twenty_W_G primes_twenty_W_G
    823 1 5 100 modulus_twenty_W_G primes_twenty_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_twenty_W_G.toFinset, q) = NQ_twenty_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_twenty_W_G_eq.symm)
  have hdvd : 232792560 * NQ_twenty_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_20_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 20) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_twenty_W_G) (Q := primes_twenty_W_G.toFinset) (facs := facsBase20)
    (tab := GcdShiftGen.dmaxTable 20) (Mn := StagedCells.sharpM_20)
    (B_mid := B_mid2_twenty_W_G) (B_prior := (some B_mid1_twenty_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_20_ok hdvd GcdShiftGen.checkDmaxTable_20_ok sharpM_20_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_twenty_W_G_m1 hprev hgenum hprime_divs v hv hprim)
    ivList_20_G_m2 Wlo_20_G_m2 Whi_20_G_m2 capsOf_20_G_m2 (fun _ => Fin 7) chainOf_20_G_m2
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_20_G_m2], by norm_num [Wlo_20_G_m2]; linarith, by norm_num [Whi_20_G_m2]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_20 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_20_zero_4 a hra ha_le; omega
      · have hrow : effCapG_20 5 a ≤ 699 := effCapG_20_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_20_G_m2 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m2 iv ⟨0, by omega⟩).Dcell = 699 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 6 a ≤ 60980 := effCapG_20_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_20_G_m2 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m2 iv ⟨1, by omega⟩).Dcell = 60980 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 7 a ≤ 1158617 := effCapG_20_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_20_G_m2 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m2 iv ⟨2, by omega⟩).Dcell = 1158617 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 8 a ≤ 22013712 := effCapG_20_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_20_G_m2 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m2 iv ⟨3, by omega⟩).Dcell = 22013712 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 9 a ≤ 418260521 := effCapG_20_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_20_G_m2 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m2 iv ⟨4, by omega⟩).Dcell = 418260521 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 10 a ≤ 7946949897 := effCapG_20_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_20_G_m2 iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m2 iv ⟨5, by omega⟩).Dcell = 7946949897 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 11 a ≤ 116490258898219 := effCapG_20_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_20_G_m2 iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m2 iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_20_G_m2 iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_20_G_m2 iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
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
      · rw [show chainOf_20_G_m2 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_20_G_m2_i0_r5 from rfl]; dsimp only [chain_20_G_m2_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (65073 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m2 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_20_G_m2_i0_r6 from rfl]; dsimp only [chain_20_G_m2_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (10529 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m2 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_20_G_m2_i0_r7 from rfl]; dsimp only [chain_20_G_m2_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2122 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m2 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_20_G_m2_i0_r8 from rfl]; dsimp only [chain_20_G_m2_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (6819 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m2 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_20_G_m2_i0_r9 from rfl]; dsimp only [chain_20_G_m2_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (13643 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m2 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_20_G_m2_i0_r10 from rfl]; dsimp only [chain_20_G_m2_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (3361 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m2 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_20_G_m2_i0_r11 from rfl]; dsimp only [chain_20_G_m2_i0_r11]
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
        (by simpa [capsOf_20_G_m2, caps_20_w10_1] using hRle) (by simpa [capsOf_20_G_m2, caps_20_w10_1] using hcap_ne) s hs
      simpa [Whi_20_G_m2] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_20_G_m2_i0_r5_ok
      · exact chain_20_G_m2_i0_r6_ok
      · exact chain_20_G_m2_i0_r7_ok
      · exact chain_20_G_m2_i0_r8_ok
      · exact chain_20_G_m2_i0_r9_ok
      · exact chain_20_G_m2_i0_r10_ok
      · exact chain_20_G_m2_i0_r11_ok

def B_mid3_twenty_W_G : ℚ := 828

def chain_20_G_m3_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 37280000 / 21691,
  Dcell := 699,
  W_lo := 1 / 2,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000],
    B' := 24783 / 25,
    cert := { m := 1982, r := 16 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 7340900000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 1 / 126, 29 / 2000, 43 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 7 / 125, 67 / 1000, 27 / 400, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 48629 / 100000000, 64839 / 100000000, 21613 / 25000000, 11527 / 10000000, 76847 / 50000000, 102463 / 50000000, 54647 / 20000000, 182157 / 50000000, 485753 / 100000000, 386879 / 50000000, 515839 / 50000000],
        B' := 4838 / 5,
        cert := { m := 1935, r := 1 / 5, t := 4 }
      },
      closures := [
        ((4, 14), .pdd (223 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .pdd (261 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 16), .pdd (30) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 12), .pdd (389 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (447 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .pdd (529 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 15), .pdd (62) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (68) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (399 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (459 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 14), .pdd (109) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 10), .pdd (137) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 11), .pdd (165) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 12), .pdd (194) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 13), .pdd (223) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (246) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (305) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (367) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 12), .pdd (431) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 8), .pdd (360) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 9), .pdd (464) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 10), .pdd (577) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 11), .pdd (694) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 7), .pdd (821) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 8), .pdd (1110) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 9), .pdd (1440) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 10), .pdd (1780) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 7), .pdd (1410) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 8), .pdd (1910) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 9), .pdd (2460) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 6), .pdd (3120) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 7), .pdd (4470) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 8), .pdd (6050) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 6), .pdd (3820) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 7), .pdd (5460) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 685060000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 21 / 2000, 33 / 2000, 1 / 40, 73 / 2000, 89 / 2000, 27 / 500, 111 / 2000, 67 / 1000, 71 / 1000, 21 / 250, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 7781 / 100000000, 17023 / 50000000, 13169 / 25000000, 14047 / 20000000, 93647 / 100000000, 124863 / 100000000, 41621 / 25000000, 221979 / 100000000, 73993 / 25000000, 39463 / 10000000, 263087 / 50000000, 350783 / 50000000, 467711 / 50000000],
        B' := 95427 / 100,
        cert := { m := 1908, r := 27 / 50, t := 4 }
      },
      closures := [
        ((3, 16), .pdd (78 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 17), .pdd (86 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (168 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .pdd (189 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((5, 12), .pdd (597 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (651 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .pdd (147 / 2) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((6, 10), .pdd (444 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (496 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (109) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (119) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 14), .pdd (135) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 9), .pdd (177) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 10), .pdd (200) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 11), .pdd (223) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 12), .pdd (246) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 13), .pdd (268) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 8), .pdd (313) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (360) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (407) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (455) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 12), .pdd (501) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 7), .pdd (821) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 8), .pdd (959) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 9), .pdd (1100) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 10), .pdd (1250) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 11), .pdd (1390) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 7), .pdd (1430) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 8), .pdd (1670) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 9), .pdd (1930) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 10), .pdd (2180) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 6), .pdd (3140) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 7), .pdd (3690) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 8), .pdd (4310) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 9), .pdd (4960) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 6), .pdd (4970) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 7), .pdd (5840) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 8), .pdd (6810) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 180510000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 11 / 1000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 21 / 250, 91 / 1000, 43 / 400],
        ds := [2267 / 100000000, 7781 / 100000000, 7669 / 20000000, 64917 / 100000000, 86557 / 100000000, 11541 / 10000000, 3847 / 2500000, 102587 / 50000000, 136783 / 50000000, 72951 / 20000000, 486341 / 100000000, 129691 / 20000000, 864607 / 100000000, 81873 / 6250000],
        B' := 46441 / 50,
        cert := { m := 1857, r := 16 / 25, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (91 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 16), .pdd (199 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 13), .pdd (157 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (173 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .pdd (381 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((5, 11), .pdd (292 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 12), .pdd (311 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (329 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .pdd (145 / 2) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((6, 10), .pdd (138) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (147) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (157) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (166) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 14), .pdd (183) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 8), .pdd (546) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (589) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (633) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (677) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 12), .pdd (721) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 7), .pdd (884) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 8), .pdd (949) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 9), .pdd (1020) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 10), .pdd (1100) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 11), .pdd (1180) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 6), .pdd (3580) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 7), .pdd (3760) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 8), .pdd (4040) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 9), .pdd (4360) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 5), .pdd (23600) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 6), .pdd (23000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 7), .pdd (24200) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((14, 5), .pdd (31500) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((14, 6), .pdd (30800) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 14162000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 3 / 200, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 141 / 2000, 163 / 2000, 21 / 250, 421 / 4000, 43 / 400, 43 / 400],
        ds := [2267 / 100000000, 9831 / 100000000, 25133 / 50000000, 33511 / 50000000, 89363 / 100000000, 119151 / 100000000, 158869 / 100000000, 105913 / 50000000, 56487 / 20000000, 376581 / 100000000, 125527 / 25000000, 334739 / 50000000, 446319 / 50000000, 238037 / 20000000],
        B' := 46077 / 50,
        cert := { m := 1843, r := 2 / 25, t := 2 }
      },
      closures := [
        ((2, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 14), .pdd (113 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 15), .pdd (119 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 16), .pdd (251 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 12), .pdd (236 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 13), .pdd (236 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (99 / 2) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .pdd (261 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((5, 10), .pdd (949 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 11), .pdd (468 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 12), .pdd (931 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (931 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .pdd (977 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((6, 9), .pdd (231) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 10), .pdd (225) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (222) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (221) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (221) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 14), .pdd (232) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 8), .pdd (546) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 9), .pdd (520) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 10), .pdd (507) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 11), .pdd (500) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 12), .pdd (497) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 13), .pdd (497) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 7), .pdd (1280) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 8), .pdd (1170) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (1120) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (1090) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (1070) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 12), .pdd (1070) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 6), .pdd (3160) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 7), .pdd (2690) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 8), .pdd (2460) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 9), .pdd (2350) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 10), .pdd (2290) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 11), .pdd (2260) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 6), .pdd (5910) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 7), .pdd (5030) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 8), .pdd (4600) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 9), .pdd (4390) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 10), .pdd (4270) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 5), .pdd (25500) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 6), .pdd (18500) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 7), .pdd (15700) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 8), .pdd (14400) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 5), .pdd (65600) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 6), .pdd (47600) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 7), .pdd (40500) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 6840100000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 7 / 1000, 33 / 2000, 13 / 500, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400, 109 / 1000],
        ds := [2267 / 100000000, 1733 / 10000000, 51601 / 100000000, 34401 / 50000000, 11467 / 12500000, 24463 / 20000000, 163087 / 100000000, 4349 / 2000000, 144967 / 50000000, 386579 / 100000000, 515439 / 100000000, 171813 / 25000000, 916337 / 100000000, 1221783 / 100000000],
        B' := 22818 / 25,
        cert := { m := 1825, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (62 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 14), .pdd (49 / 2) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 15), .pdd (128 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 16), .pdd (133 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 11), .pdd (567 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 12), .pdd (553 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 13), .pdd (272 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (281 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .pdd (293 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((9, 6), .pdd (4680) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 7), .pdd (3740) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 8), .pdd (3280) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 9), .pdd (3010) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 10), .pdd (2850) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 11), .pdd (2750) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 5), .pdd (24800) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 6), .pdd (16500) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 7), .pdd (13200) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 8), .pdd (11600) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 9), .pdd (10600) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((14, 4), .pdd (670000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((14, 5), .pdd (291000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((14, 6), .pdd (194000) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 2833300000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 17 / 1000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400, 51 / 400],
        ds := [2267 / 100000000, 2023 / 10000000, 8451 / 12500000, 2817 / 3125000, 120193 / 100000000, 80129 / 50000000, 106839 / 50000000, 56981 / 20000000, 189937 / 50000000, 506499 / 100000000, 675333 / 100000000, 225111 / 25000000, 75037 / 6250000, 469953 / 25000000],
        B' := 17543 / 20,
        cert := { m := 1754, r := 3 / 10, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (141 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 13), .pdd (291 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 14), .pdd (148 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 15), .pdd (152 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 16), .pdd (313 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 11), .pdd (314 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 12), .pdd (599 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 13), .pdd (577 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (587 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .pdd (603 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((14, 4), .pdd (672000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((14, 5), .pdd (250000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((14, 6), .pdd (150000) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 80767000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 13 / 1000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125],
        ds := [4899 / 100000000, 59967 / 100000000, 19989 / 25000000, 106609 / 100000000, 71073 / 50000000, 189529 / 100000000, 126353 / 50000000, 168471 / 50000000, 56157 / 12500000, 18719 / 3125000, 399339 / 50000000, 212981 / 20000000, 709937 / 50000000, 946583 / 50000000],
        B' := 16801 / 20,
        cert := { m := 1680, r := 1 / 10, t := 2 }
      },
      closures := [
        ((1, 19), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 15), .pdd (104 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 16), .pdd (203 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 12), .pdd (643 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 13), .pdd (286 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 14), .pdd (272 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 15), .pdd (263 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((13, 4), .pdd (7560000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 5), .pdd (1510000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 6), .pdd (599000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 7), .pdd (331000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((14, 4), .pdd (11000000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((14, 5), .pdd (2200000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((14, 6), .pdd (873000) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 1977900000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125],
        ds := [2249 / 10000000, 5981 / 10000000, 319 / 400000, 5317 / 5000000, 14179 / 10000000, 9453 / 5000000, 25209 / 10000000, 8403 / 2500000, 44817 / 10000000, 59757 / 10000000, 79677 / 10000000, 26559 / 2500000, 8853 / 625000, 37773 / 2000000],
        B' := 82513 / 100,
        cert := { m := 1650, r := 13 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (189 / 50) { m := 1680, r := 0, t := 1 } 841 0 0 1),
        ((1, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 14), .pdd (56 / 5) { m := 1680, r := 0, t := 1 } 841 0 0 1),
        ((2, 15), .pdd (113 / 10) { m := 1680, r := 0, t := 1 } 841 0 0 1),
        ((2, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1656, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_G_m3_i0_r5_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid3_twenty_W_G (some B_mid2_twenty_W_G) caps_20_w10_1 chain_20_G_m3_i0_r5 = true := by
  decide +kernel

def chain_20_G_m3_i0_r6 : WIntervalChainRat := {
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
        Rs := [1 / 420, 2 / 399, 1 / 126, 7 / 500, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 53 / 1000, 109 / 2000, 67 / 1000, 67 / 1000, 33 / 400],
        ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 47901 / 100000000, 15967 / 25000000, 42579 / 50000000, 22709 / 20000000, 75697 / 50000000, 201859 / 100000000, 134573 / 50000000, 179431 / 50000000, 478483 / 100000000, 926807 / 100000000],
        B' := 48411 / 50,
        cert := { m := 1936, r := 11 / 25, t := 4 }
      },
      closures := [
        ((4, 14), .pdd (114 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .pdd (267 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 16), .pdd (154 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (234 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .pdd (56) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 15), .pdd (657 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (293 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (721 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (442 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 14), .pdd (106) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 10), .pdd (117) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 11), .pdd (142) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 12), .pdd (175) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 13), .pdd (215) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (205) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (259) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (317) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 12), .pdd (390) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 8), .pdd (321) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 9), .pdd (423) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 10), .pdd (535) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 11), .pdd (654) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 8), .pdd (998) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 9), .pdd (1320) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 10), .pdd (1670) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 7), .pdd (1120) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 8), .pdd (1560) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 9), .pdd (2060) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 7), .pdd (3650) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 8), .pdd (5090) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 6), .pdd (3160) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 7), .pdd (4700) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 589580000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 21 / 2000, 17 / 1000, 1 / 40, 7 / 200, 89 / 2000, 13 / 250, 109 / 2000, 67 / 1000, 137 / 2000, 21 / 250, 21 / 250],
        ds := [2267 / 100000000, 7781 / 100000000, 17023 / 50000000, 55257 / 100000000, 18419 / 25000000, 19647 / 20000000, 130981 / 100000000, 87321 / 50000000, 232857 / 100000000, 310477 / 100000000, 41397 / 10000000, 551961 / 100000000, 735949 / 100000000],
        B' := 94957 / 100,
        cert := { m := 1899, r := 7 / 50, t := 2 }
      },
      closures := [
        ((3, 16), .pdd (16) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 17), .pdd (177 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 13), .pdd (146 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (166 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .pdd (373 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((5, 12), .pdd (288 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (133 / 2) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .pdd (757 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((6, 10), .pdd (446 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (100) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (115) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (133) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 14), .pdd (151) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 9), .pdd (161) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 10), .pdd (184) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 11), .pdd (207) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 12), .pdd (237) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 13), .pdd (274) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 8), .pdd (313) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (364) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (416) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (468) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 12), .pdd (537) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 8), .pdd (913) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 9), .pdd (1060) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 10), .pdd (1220) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 11), .pdd (1370) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 7), .pdd (1270) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 8), .pdd (1510) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 9), .pdd (1750) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 10), .pdd (2010) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 6), .pdd (3130) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 7), .pdd (3760) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 8), .pdd (4450) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 9), .pdd (5180) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 6), .pdd (4320) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 7), .pdd (5170) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 8), .pdd (6130) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 6), .pdd (13200) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 7), .pdd (15900) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 91297000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 13 / 1000, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250, 21 / 250, 191 / 2000],
        ds := [2267 / 100000000, 7781 / 100000000, 53469 / 100000000, 71293 / 100000000, 47529 / 50000000, 25349 / 20000000, 84497 / 50000000, 112663 / 50000000, 60087 / 20000000, 20029 / 5000000, 534107 / 100000000, 712143 / 100000000, 237381 / 25000000],
        B' := 45979 / 50,
        cert := { m := 1839, r := 4 / 25, t := 2 }
      },
      closures := [
        ((3, 15), .pdd (89 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 16), .pdd (193 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 13), .pdd (371 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (407 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .pdd (443 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((5, 11), .pdd (641 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 12), .pdd (70) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (388 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .pdd (426 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((6, 10), .pdd (152) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (162) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (177) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (196) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 14), .pdd (215) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 8), .pdd (620) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (659) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (701) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (743) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 12), .pdd (812) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 7), .pdd (1020) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 8), .pdd (1080) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 9), .pdd (1150) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 10), .pdd (1220) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 11), .pdd (1290) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 6), .pdd (4240) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 7), .pdd (4350) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 8), .pdd (4590) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 9), .pdd (4880) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 5), .pdd (23200) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 6), .pdd (21900) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 7), .pdd (22500) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 4547900000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 33 / 2000, 13 / 500, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400],
        ds := [2267 / 100000000, 2023 / 10000000, 8451 / 12500000, 2817 / 3125000, 120193 / 100000000, 80129 / 50000000, 106839 / 50000000, 56981 / 20000000, 189937 / 50000000, 506499 / 100000000, 675333 / 100000000, 225111 / 25000000, 75037 / 6250000],
        B' := 88421 / 100,
        cert := { m := 1768, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (127 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 14), .pdd (269 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 15), .pdd (279 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 16), .pdd (289 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 11), .pdd (57) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 12), .pdd (115 / 2) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 13), .pdd (298 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (617 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .pdd (639 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((5, 10), .pdd (123) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 11), .pdd (119) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 12), .pdd (120) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (124) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .pdd (129) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((6, 9), .pdd (309) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 10), .pdd (292) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (281) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (284) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (294) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 14), .pdd (305) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 8), .pdd (756) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 9), .pdd (695) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 10), .pdd (657) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 11), .pdd (633) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 12), .pdd (639) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 13), .pdd (663) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 7), .pdd (1860) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 8), .pdd (1620) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (1490) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (1410) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (1360) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 12), .pdd (1370) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 6), .pdd (4720) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 7), .pdd (3770) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 8), .pdd (3300) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 9), .pdd (3030) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 10), .pdd (2870) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 11), .pdd (2760) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 6), .pdd (9130) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 7), .pdd (7290) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 8), .pdd (6380) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 9), .pdd (5860) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 10), .pdd (5540) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 5), .pdd (25000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 6), .pdd (16700) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 7), .pdd (13300) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 8), .pdd (11600) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 9), .pdd (10700) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 5), .pdd (43000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 6), .pdd (28600) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 7), .pdd (22800) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 8), .pdd (20000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 5), .pdd (111000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 6), .pdd (73500) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 7), .pdd (58800) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 132460000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 400, 13 / 1000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000],
        ds := [2499 / 100000000, 249 / 400000, 83001 / 100000000, 110669 / 100000000, 147559 / 100000000, 98373 / 50000000, 262329 / 100000000, 349773 / 100000000, 93273 / 20000000, 31091 / 5000000, 414547 / 50000000, 1105459 / 100000000, 736973 / 50000000],
        B' := 21236 / 25,
        cert := { m := 1698, r := 22 / 25, t := 4 }
      },
      closures := [
        ((1, 19), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 15), .pdd (92 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 16), .pdd (181 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 17), .pdd (179 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 12), .pdd (257 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 13), .pdd (246 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 14), .pdd (238 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 15), .pdd (93 / 2) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 11), .pdd (147) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 12), .pdd (135) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 13), .pdd (129) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (125) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((13, 4), .pdd (3480000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 5), .pdd (811000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 6), .pdd (358000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((13, 7), .pdd (213000) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 4089400000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000],
        ds := [1209 / 10000000, 6213 / 10000000, 1657 / 2000000, 11047 / 10000000, 1473 / 1000000, 491 / 250000, 26187 / 10000000, 34917 / 10000000, 46557 / 10000000, 15519 / 2500000, 82769 / 10000000, 110359 / 10000000, 73573 / 5000000],
        B' := 20847 / 25,
        cert := { m := 1667, r := 19 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 14), .pdd (187 / 10) { m := 1698, r := 0, t := 1 } 850 0 0 1),
        ((2, 15), .pdd (91 / 5) { m := 1698, r := 0, t := 1 } 850 0 0 1),
        ((2, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1656, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 863230000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000],
        ds := [2249 / 10000000, 3101 / 5000000, 827 / 1000000, 11027 / 10000000, 14703 / 10000000, 3921 / 2000000, 1307 / 500000, 17427 / 5000000, 5809 / 1250000, 61963 / 10000000, 41309 / 5000000, 55079 / 5000000, 73439 / 5000000],
        B' := 82789 / 100,
        cert := { m := 1655, r := 39 / 50, t := 6 }
      },
      closures := [
        ((1, 17), .pdd (61 / 20) { m := 1667, r := 0, t := 1 } 834 0 0 1),
        ((1, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1656, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_G_m3_i0_r6_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid3_twenty_W_G (some B_mid2_twenty_W_G) caps_20_w10_1 chain_20_G_m3_i0_r6 = true := by
  decide +kernel

def chain_20_G_m3_i0_r7 : WIntervalChainRat := {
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
        Rs := [1 / 420, 2 / 399, 19 / 2000, 33 / 2000, 1 / 40, 61 / 2000, 19 / 500, 89 / 2000, 109 / 2000, 13 / 200, 67 / 1000, 39 / 500],
        ds := [2267 / 100000000, 7781 / 100000000, 26047 / 100000000, 64869 / 100000000, 21623 / 25000000, 115323 / 100000000, 30753 / 20000000, 10251 / 5000000, 3417 / 1250000, 364481 / 100000000, 19439 / 4000000, 647967 / 100000000],
        B' := 9203 / 10,
        cert := { m := 1840, r := 3 / 5, t := 4 }
      },
      closures := [
        ((3, 16), .pdd (76 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 17), .pdd (169 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (289 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .pdd (164 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((5, 12), .pdd (233 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (274 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .pdd (316 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 15), .pdd (359 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (104) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (125) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (146) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 14), .pdd (169) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 9), .pdd (156) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 10), .pdd (191) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 11), .pdd (236) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 12), .pdd (283) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 13), .pdd (333) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (370) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (454) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (560) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 12), .pdd (673) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 8), .pdd (569) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 9), .pdd (699) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 10), .pdd (857) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 11), .pdd (1060) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 7), .pdd (824) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 8), .pdd (1040) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 9), .pdd (1280) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 10), .pdd (1570) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 7), .pdd (2380) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 8), .pdd (3020) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 9), .pdd (3710) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 6), .pdd (3140) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 7), .pdd (4120) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 8), .pdd (5220) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 3940400000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 33 / 2000, 53 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 9 / 100, 421 / 4000],
        ds := [2267 / 100000000, 2023 / 10000000, 86391 / 100000000, 1161 / 1000000, 387 / 250000, 129 / 62500, 43 / 15625, 183467 / 50000000, 244623 / 50000000, 652329 / 100000000, 217443 / 25000000, 238181 / 20000000],
        B' := 8461 / 10,
        cert := { m := 1692, r := 1 / 5, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (13) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 14), .pdd (277 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 15), .pdd (143 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 16), .pdd (148 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 11), .pdd (559 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 12), .pdd (289 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 13), .pdd (597 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (309 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .pdd (639 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((5, 10), .pdd (116) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 11), .pdd (120) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 12), .pdd (124) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (128) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .pdd (132) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((6, 9), .pdd (280) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 10), .pdd (275) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (284) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (293) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (303) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 14), .pdd (313) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 8), .pdd (678) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 9), .pdd (631) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 10), .pdd (620) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 11), .pdd (639) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 12), .pdd (660) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 13), .pdd (682) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 7), .pdd (1640) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 8), .pdd (1460) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (1350) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (1330) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (1370) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 12), .pdd (1420) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 6), .pdd (4090) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 7), .pdd (3330) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 8), .pdd (2960) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 9), .pdd (2750) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 10), .pdd (2710) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 11), .pdd (2790) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 6), .pdd (7900) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 7), .pdd (6440) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 8), .pdd (5720) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 9), .pdd (5320) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 10), .pdd (5230) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 5), .pdd (23600) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 6), .pdd (16200) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 7), .pdd (13200) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 8), .pdd (11700) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 9), .pdd (10900) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 5), .pdd (36100) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 6), .pdd (24700) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 7), .pdd (20200) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((12, 8), .pdd (17900) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 2361600000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000],
        ds := [2249 / 10000000, 6451 / 10000000, 4319 / 5000000, 5759 / 5000000, 7679 / 5000000, 10239 / 5000000, 5461 / 2000000, 36407 / 10000000, 48543 / 10000000, 2589 / 400000, 86301 / 10000000, 115069 / 10000000],
        B' := 81253 / 100,
        cert := { m := 1625, r := 3 / 50, t := 2 }
      },
      closures := [
        ((1, 17), .pdd (26 / 5) { m := 1692, r := 0, t := 1 } 847 8 11 100),
        ((1, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 14), .pdd (33 / 2) { m := 1692, r := 0, t := 1 } 847 0 0 1),
        ((2, 15), .pdd (81 / 5) { m := 1692, r := 0, t := 1 } 847 0 0 1),
        ((2, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 12), .pdd (483 / 10) { m := 1692, r := 0, t := 1 } 847 0 0 1),
        ((3, 13), .pdd (467 / 10) { m := 1692, r := 0, t := 1 } 847 0 0 1),
        ((3, 14), .pdd (91 / 2) { m := 1692, r := 0, t := 1 } 847 0 0 1),
        ((3, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 11), .pdd (133) { m := 1692, r := 0, t := 1 } 847 0 0 1),
        ((4, 12), .pdd (127) { m := 1692, r := 0, t := 1 } 847 0 0 1),
        ((4, 13), .pdd (123) { m := 1692, r := 0, t := 1 } 847 0 0 1),
        ((4, 14), .pdd (120) { m := 1692, r := 0, t := 1 } 847 0 0 1),
        ((4, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((11, 5), .pdd (150000) { m := 1692, r := 0, t := 1 } 847 0 0 1),
        ((11, 6), .pdd (79800) { m := 1692, r := 0, t := 1 } 847 0 0 1),
        ((11, 7), .pdd (53200) { m := 1692, r := 0, t := 1 } 847 0 0 1),
        ((11, 8), .pdd (40200) { m := 1692, r := 0, t := 1 } 847 0 0 1),
        ((11, 9), .pdd (32800) { m := 1692, r := 0, t := 1 } 847 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m3_i0_r7_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid3_twenty_W_G (some B_mid2_twenty_W_G) caps_20_w10_1 chain_20_G_m3_i0_r7 = true := by
  decide +kernel

def chain_20_G_m3_i0_r8 : WIntervalChainRat := {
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
        Rs := [1 / 420, 2 / 399, 3 / 250, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 61 / 1000, 67 / 1000, 39 / 500],
        ds := [2267 / 100000000, 7781 / 100000000, 9509 / 20000000, 88101 / 100000000, 29367 / 25000000, 9789 / 6250000, 208833 / 100000000, 69611 / 25000000, 371259 / 100000000, 123753 / 25000000, 41251 / 6250000],
        B' := 87103 / 100,
        cert := { m := 1742, r := 3 / 50, t := 2 }
      },
      closures := [
        ((3, 15), .pdd (181 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 16), .pdd (98 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 13), .pdd (171 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (189 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .pdd (413 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((5, 11), .pdd (284 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 12), .pdd (321 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (358 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .pdd (791 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((6, 10), .pdd (125) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (143) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (162) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (181) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 14), .pdd (199) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 9), .pdd (247) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 10), .pdd (289) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 11), .pdd (332) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 12), .pdd (375) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 13), .pdd (418) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 8), .pdd (409) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (490) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (573) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (658) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 12), .pdd (744) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 7), .pdd (828) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 8), .pdd (957) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 9), .pdd (1140) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 10), .pdd (1340) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 11), .pdd (1540) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 7), .pdd (1950) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 8), .pdd (2250) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 9), .pdd (2690) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 10), .pdd (3150) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 6), .pdd (3130) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 7), .pdd (3490) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 8), .pdd (4030) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 9), .pdd (4820) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 22960000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000],
        ds := [4899 / 100000000, 68341 / 100000000, 45561 / 50000000, 15187 / 12500000, 32399 / 20000000, 107997 / 50000000, 287993 / 100000000, 383991 / 100000000, 127997 / 25000000, 682651 / 100000000, 455101 / 50000000],
        B' := 40469 / 50,
        cert := { m := 1618, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 19), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 14), .pdd (263 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 15), .pdd (25) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 16), .pdd (24) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 12), .pdd (84) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 13), .pdd (387 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 14), .pdd (145 / 2) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 15), .pdd (689 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 11), .pdd (245) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 12), .pdd (221) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 13), .pdd (203) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (191) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((5, 10), .pdd (695) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 11), .pdd (608) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 12), .pdd (549) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (506) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .pdd (474) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((6, 9), .pdd (1960) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 10), .pdd (1650) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (1440) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (1300) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (1200) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 14), .pdd (1120) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 8), .pdd (5580) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 9), .pdd (4410) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 10), .pdd (3710) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 11), .pdd (3250) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 12), .pdd (2930) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 13), .pdd (2700) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 7), .pdd (17700) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 8), .pdd (12000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (9470) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (7960) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (6970) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 12), .pdd (6290) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 6), .pdd (65400) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 7), .pdd (35900) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 8), .pdd (24400) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 9), .pdd (19300) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 10), .pdd (16200) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 11), .pdd (14200) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 6), .pdd (126000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 7), .pdd (69400) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 8), .pdd (47100) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 9), .pdd (37200) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 10), .pdd (31300) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 5), .pdd (587000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 6), .pdd (231000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 7), .pdd (127000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 8), .pdd (86000) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((11, 9), .pdd (68000) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m3_i0_r8_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid3_twenty_W_G (some B_mid2_twenty_W_G) caps_20_w10_1 chain_20_G_m3_i0_r8 = true := by
  decide +kernel

def chain_20_G_m3_i0_r9 : WIntervalChainRat := {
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
        Rs := [1 / 420, 13 / 2000, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 67 / 1000, 163 / 2000],
        ds := [2267 / 100000000, 1463 / 10000000, 22831 / 25000000, 60883 / 50000000, 32471 / 20000000, 108237 / 50000000, 36079 / 12500000, 384843 / 100000000, 128281 / 25000000, 861213 / 100000000],
        B' := 8147 / 10,
        cert := { m := 1629, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (62 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 14), .pdd (231 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 15), .pdd (121 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 16), .pdd (126 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 12), .pdd (507 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 13), .pdd (533 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (559 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .pdd (117 / 2) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((5, 10), .pdd (901 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 11), .pdd (95) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 12), .pdd (100) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (105) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .pdd (110) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((6, 9), .pdd (203) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 10), .pdd (214) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (225) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (237) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (249) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 14), .pdd (261) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 8), .pdd (435) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 9), .pdd (456) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 10), .pdd (481) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 11), .pdd (507) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 12), .pdd (534) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 13), .pdd (561) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 7), .pdd (900) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 8), .pdd (933) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (979) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (1030) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (1090) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 12), .pdd (1150) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 7), .pdd (2220) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 8), .pdd (2300) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 9), .pdd (2420) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 10), .pdd (2550) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 11), .pdd (2690) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 6), .pdd (3540) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 7), .pdd (3540) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 8), .pdd (3670) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 9), .pdd (3850) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((10, 10), .pdd (4060) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m3_i0_r9_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid3_twenty_W_G (some B_mid2_twenty_W_G) caps_20_w10_1 chain_20_G_m3_i0_r9 = true := by
  decide +kernel

def chain_20_G_m3_i0_r10 : WIntervalChainRat := {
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
        Rs := [1 / 420, 21 / 2000, 43 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800],
        ds := [2267 / 100000000, 10457 / 25000000, 50997 / 50000000, 135993 / 100000000, 7253 / 4000000, 241767 / 100000000, 80589 / 25000000, 26863 / 6250000, 286539 / 50000000],
        B' := 7993 / 10,
        cert := { m := 1598, r := 3 / 5, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (83 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 17), .pdd (83 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 12), .pdd (387 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 13), .pdd (38) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 14), .pdd (75 / 2) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 15), .pdd (373 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 11), .pdd (101) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 12), .pdd (981 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 13), .pdd (963 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (476 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((5, 10), .pdd (263) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 11), .pdd (251) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 12), .pdd (244) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (239) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .pdd (237) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((6, 9), .pdd (665) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 10), .pdd (623) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (596) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (579) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (568) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 14), .pdd (561) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 8), .pdd (1650) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 9), .pdd (1500) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 10), .pdd (1400) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 11), .pdd (1340) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 12), .pdd (1300) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 13), .pdd (1280) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 7), .pdd (4150) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 8), .pdd (3550) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (3210) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (3010) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (2880) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 12), .pdd (2800) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 6), .pdd (10900) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 7), .pdd (8430) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 8), .pdd (7220) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 9), .pdd (6530) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 10), .pdd (6120) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((9, 11), .pdd (5850) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_m3_i0_r10_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid3_twenty_W_G (some B_mid2_twenty_W_G) caps_20_w10_1 chain_20_G_m3_i0_r10 = true := by
  decide +kernel

def chain_20_G_m3_i0_r11 : WIntervalChainRat := {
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
        Rs := [1 / 420, 3 / 500, 33 / 2000, 1 / 40, 9 / 250, 179 / 4000, 53 / 1000, 247 / 4000],
        ds := [2267 / 100000000, 12131 / 100000000, 9449 / 10000000, 28217 / 20000000, 24591 / 12500000, 52461 / 20000000, 17487 / 5000000, 466321 / 100000000],
        B' := 85703 / 100,
        cert := { m := 1714, r := 3 / 50, t := 2 }
      },
      closures := [
        ((2, 17), .pdd (63 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((2, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 14), .pdd (221 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 15), .pdd (116 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 16), .pdd (243 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 12), .pdd (241 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 13), .pdd (509 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .pdd (107 / 2) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 15), .pdd (281 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((5, 10), .pdd (889 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 11), .pdd (943 / 10) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 12), .pdd (499 / 5) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (105) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .pdd (111) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((5, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((6, 9), .pdd (189) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 10), .pdd (201) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (213) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (226) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (238) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((6, 14), .pdd (250) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 8), .pdd (403) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 9), .pdd (426) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 10), .pdd (453) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 11), .pdd (480) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 12), .pdd (508) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((7, 13), .pdd (536) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 7), .pdd (825) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 8), .pdd (864) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (915) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (971) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (1030) { m := 1720, r := 0, t := 1 } 860 0 0 1),
        ((8, 12), .pdd (1090) { m := 1720, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 377550000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000],
        ds := [2249 / 10000000, 6451 / 10000000, 10377 / 10000000, 13837 / 10000000, 369 / 200000, 123 / 50000, 32801 / 10000000, 8747 / 2000000],
        B' := 4096 / 5,
        cert := { m := 1638, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (137 / 10) { m := 1714, r := 0, t := 1 } 858 0 0 1),
        ((1, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 14), .pdd (111 / 2) { m := 1714, r := 0, t := 1 } 858 0 0 1),
        ((2, 15), .pdd (249 / 5) { m := 1714, r := 0, t := 1 } 858 0 0 1),
        ((2, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 12), .pdd (203) { m := 1714, r := 0, t := 1 } 858 0 0 1),
        ((3, 13), .pdd (174) { m := 1714, r := 0, t := 1 } 858 0 0 1),
        ((3, 14), .pdd (153) { m := 1714, r := 0, t := 1 } 858 0 0 1),
        ((3, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 11), .pdd (644) { m := 1714, r := 0, t := 1 } 858 0 0 1),
        ((4, 12), .pdd (534) { m := 1714, r := 0, t := 1 } 858 0 0 1),
        ((4, 13), .pdd (457) { m := 1714, r := 0, t := 1 } 858 0 0 1),
        ((4, 14), .pdd (402) { m := 1714, r := 0, t := 1 } 858 0 0 1),
        ((4, 15), .dmax { m := 1656, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1656, r := 0, t := 1 }),
        ((5, 10), .pdd (2020) { m := 1714, r := 0, t := 1 } 858 0 0 1),
        ((5, 11), .pdd (1600) { m := 1714, r := 0, t := 1 } 858 0 0 1),
        ((5, 12), .pdd (1330) { m := 1714, r := 0, t := 1 } 858 0 0 1),
        ((5, 13), .pdd (1140) { m := 1714, r := 0, t := 1 } 858 0 0 1),
        ((5, 14), .pdd (1000) { m := 1714, r := 0, t := 1 } 858 0 0 1),
        ((5, 15), .dmax { m := 1656, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_G_m3_i0_r11_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_mid3_twenty_W_G (some B_mid2_twenty_W_G) caps_20_w10_1 chain_20_G_m3_i0_r11 = true := by
  decide +kernel

private def Wlo_20_G_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_20_G_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 10

private def capsOf_20_G_m3 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_20_w10_1

private def chainOf_20_G_m3 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_20_G_m3_i0_r5
  | _, 1 => chain_20_G_m3_i0_r6
  | _, 2 => chain_20_G_m3_i0_r7
  | _, 3 => chain_20_G_m3_i0_r8
  | _, 4 => chain_20_G_m3_i0_r9
  | _, 5 => chain_20_G_m3_i0_r10
  | _, _ => chain_20_G_m3_i0_r11

private def ivList_20_G_m3 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_twenty_W_G_m3
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 20 GenumCaps.genumCaps20)
    (hprime_divs : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_twenty_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 20 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid3_twenty_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_twenty_W_G primes_twenty_W_G
    823 1 5 100 modulus_twenty_W_G primes_twenty_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_twenty_W_G.toFinset, q) = NQ_twenty_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_twenty_W_G_eq.symm)
  have hdvd : 232792560 * NQ_twenty_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_20_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 20) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_twenty_W_G) (Q := primes_twenty_W_G.toFinset) (facs := facsBase20)
    (tab := GcdShiftGen.dmaxTable 20) (Mn := StagedCells.sharpM_20)
    (B_mid := B_mid3_twenty_W_G) (B_prior := (some B_mid2_twenty_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_20_ok hdvd GcdShiftGen.checkDmaxTable_20_ok sharpM_20_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_twenty_W_G_m2 hprev hgenum hprime_divs v hv hprim)
    ivList_20_G_m3 Wlo_20_G_m3 Whi_20_G_m3 capsOf_20_G_m3 (fun _ => Fin 7) chainOf_20_G_m3
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_20_G_m3], by norm_num [Wlo_20_G_m3]; linarith, by norm_num [Whi_20_G_m3]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_20 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_20_zero_4 a hra ha_le; omega
      · have hrow : effCapG_20 5 a ≤ 699 := effCapG_20_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_20_G_m3 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m3 iv ⟨0, by omega⟩).Dcell = 699 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 6 a ≤ 60980 := effCapG_20_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_20_G_m3 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m3 iv ⟨1, by omega⟩).Dcell = 60980 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 7 a ≤ 1158617 := effCapG_20_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_20_G_m3 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m3 iv ⟨2, by omega⟩).Dcell = 1158617 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 8 a ≤ 22013712 := effCapG_20_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_20_G_m3 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m3 iv ⟨3, by omega⟩).Dcell = 22013712 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 9 a ≤ 418260521 := effCapG_20_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_20_G_m3 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m3 iv ⟨4, by omega⟩).Dcell = 418260521 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 10 a ≤ 7946949897 := effCapG_20_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_20_G_m3 iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m3 iv ⟨5, by omega⟩).Dcell = 7946949897 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 11 a ≤ 116490258898219 := effCapG_20_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_20_G_m3 iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_20_G_m3 iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_20_G_m3 iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_20_G_m3 iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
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
      · rw [show chainOf_20_G_m3 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_20_G_m3_i0_r5 from rfl]; dsimp only [chain_20_G_m3_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (65073 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m3 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_20_G_m3_i0_r6 from rfl]; dsimp only [chain_20_G_m3_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (10529 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m3 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_20_G_m3_i0_r7 from rfl]; dsimp only [chain_20_G_m3_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2122 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m3 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_20_G_m3_i0_r8 from rfl]; dsimp only [chain_20_G_m3_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (6819 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m3 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_20_G_m3_i0_r9 from rfl]; dsimp only [chain_20_G_m3_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (13643 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m3 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_20_G_m3_i0_r10 from rfl]; dsimp only [chain_20_G_m3_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (3361 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G_m3 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_20_G_m3_i0_r11 from rfl]; dsimp only [chain_20_G_m3_i0_r11]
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
        (by simpa [capsOf_20_G_m3, caps_20_w10_1] using hRle) (by simpa [capsOf_20_G_m3, caps_20_w10_1] using hcap_ne) s hs
      simpa [Whi_20_G_m3] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_20_G_m3_i0_r5_ok
      · exact chain_20_G_m3_i0_r6_ok
      · exact chain_20_G_m3_i0_r7_ok
      · exact chain_20_G_m3_i0_r8_ok
      · exact chain_20_G_m3_i0_r9_ok
      · exact chain_20_G_m3_i0_r10_ok
      · exact chain_20_G_m3_i0_r11_ok

def caps_20_w21_4_pairs : List (ℕ × ℕ) :=
  [(3, 400), (59, 4000), (89, 4000), (59, 2000), (37, 1000), (179, 4000), (53, 1000), (31, 500), (9, 125), (83, 1000), (19, 200), (433, 4000), (493, 4000), (281, 2000), (643, 4000), (743, 4000), (87, 400), (131, 500), (0, 1)]
def caps_20_w21_4 : List ℚ := ratCapsToList caps_20_w21_4_pairs
theorem caps_20_w21_4_ok : checkRatCapsNat 20 128 21 4 caps_20_w21_4_pairs = true := by
  decide +kernel

def chain_20_G_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 37280000 / 21691,
  Dcell := 699,
  W_lo := 1 / 2,
  W_hi := 21 / 4,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000],
    B' := 24783 / 25,
    cert := { m := 1982, r := 16 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 7340900000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 1 / 126, 3 / 200, 9 / 400, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 121 / 2000, 67 / 1000, 147 / 2000, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 52953 / 100000000, 14121 / 20000000, 4707 / 5000000, 125521 / 100000000, 83681 / 50000000, 4463 / 2000000, 148767 / 50000000, 49589 / 12500000, 10579 / 2000000, 705267 / 100000000, 235089 / 25000000],
        B' := 96179 / 100,
        cert := { m := 1923, r := 29 / 50, t := 4 }
      },
      closures := [
        ((4, 14), .pdd (193 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (267 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .pdd (71 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (213 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (77 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (443 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .pdd (307 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (307 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (237 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (137 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (197 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (443 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (149 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (23 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (83 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (263 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (247 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (83 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (128 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (227 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (497 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (187 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (313 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (79 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (107 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (117 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (44) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (889 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (241 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (527 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (527 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (197 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (267 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (461 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (172 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 383040000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 21 / 2000, 1 / 50, 57 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 33 / 500, 67 / 1000, 21 / 250, 21 / 250, 23 / 250, 43 / 400],
        ds := [2267 / 100000000, 7781 / 100000000, 17023 / 50000000, 66459 / 100000000, 22153 / 25000000, 2363 / 2000000, 78767 / 50000000, 105023 / 50000000, 140031 / 50000000, 46677 / 12500000, 497889 / 100000000, 165963 / 25000000, 55321 / 6250000, 154597 / 12500000],
        B' := 92823 / 100,
        cert := { m := 1856, r := 23 / 50, t := 4 }
      },
      closures := [
        ((3, 16), .pdd (11 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .pdd (137 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (991 / 500) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (269 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (71 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .pdd (453 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (117 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (167 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (113 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (613 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .pdd (202 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (171 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (523 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (747 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (101 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (137 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (237 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (793 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (121 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (173 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (117 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (124 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (47 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (157 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (241 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (343 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (401 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (181 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (171 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (287 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (439 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (121 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (273 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (517 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (173 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (557 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (163 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (184 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (348 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (84 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (246 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (111) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 5), .pdd (389 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (341 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (997 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 5), .pdd (109 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 6), .pdd (479 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 13360000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 500, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 31 / 500, 9 / 125, 83 / 1000, 19 / 200, 43 / 400, 43 / 400, 117 / 1000],
        ds := [2267 / 100000000, 12131 / 100000000, 59543 / 100000000, 79391 / 100000000, 21171 / 20000000, 7057 / 5000000, 188187 / 100000000, 250917 / 100000000, 83639 / 25000000, 17843 / 4000000, 594767 / 100000000, 793023 / 100000000, 211473 / 20000000, 1409821 / 100000000],
        B' := 89911 / 100,
        cert := { m := 1798, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (169 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 14), .pdd (47 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (47 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (57 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 12), .pdd (57 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (179 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (114 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (142 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (313 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (43 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (281 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (353 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (899 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 9), .pdd (253 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (743 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (51 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (133 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (167 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (213 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (707 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (57 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (167 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (23) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (30) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (377 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 7), .pdd (821 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (15) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (121 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (71 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (244 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (637 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 6), .pdd (739 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (163 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (299 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (481 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (353 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (97) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 6), .pdd (69 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (153 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (56) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (901 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (132) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 5), .pdd (83 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (123 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (543 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (497 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (160) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 5), .pdd (143 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (423 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (187 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (171) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 5), .pdd (401 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (119) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (263) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 4), .pdd (78 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 5), .pdd (151 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 6), .pdd (224) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 726360000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 21 / 2000, 21 / 1000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 31 / 500, 9 / 125, 83 / 1000, 19 / 200, 433 / 4000, 493 / 4000, 281 / 2000],
        ds := [2267 / 100000000, 10457 / 25000000, 8561 / 10000000, 114147 / 100000000, 38049 / 25000000, 202929 / 100000000, 67643 / 25000000, 360763 / 100000000, 240509 / 50000000, 320679 / 50000000, 171029 / 20000000, 570097 / 50000000, 1520259 / 100000000, 506753 / 25000000],
        B' := 21079 / 25,
        cert := { m := 1686, r := 8 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (181 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 17), .pdd (52 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 12), .pdd (107 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 13), .pdd (251 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 14), .pdd (303 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (359 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (419 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 11), .pdd (437 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 12), .pdd (529 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (311 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (749 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((12, 4), .pdd (367 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 5), .pdd (106) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (225) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (389) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (594) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 4), .pdd (57) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 5), .pdd (165) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (349) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (605) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 4), .pdd (407 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 5), .pdd (237) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 6), .pdd (499) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 2699400000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 31 / 500, 9 / 125, 83 / 1000, 19 / 200, 433 / 4000, 493 / 4000, 281 / 2000],
        ds := [2249 / 10000000, 1277 / 2000000, 4257 / 5000000, 1419 / 1250000, 473 / 312500, 10091 / 5000000, 2691 / 1000000, 897 / 250000, 47841 / 10000000, 63789 / 10000000, 85053 / 10000000, 22681 / 2000000, 151207 / 10000000, 20161 / 1000000],
        B' := 20416 / 25,
        cert := { m := 1633, r := 7 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (17 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((1, 18), .pdd (181 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((1, 19), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 14), .pdd (209 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 15), .pdd (113 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 16), .dmax { m := 1645, r := 9 / 10, t := 4 }),
        ((2, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 12), .pdd (103 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 13), .pdd (107 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 14), .pdd (23 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_G_i0_r5_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_tgt_twenty_W_G (some B_mid3_twenty_W_G) caps_20_w21_4 chain_20_G_i0_r5 = true := by
  decide +kernel

def chain_20_G_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 1951360000 / 10529,
  Dcell := 60980,
  W_lo := 1 / 2,
  W_hi := 21 / 4,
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
        Rs := [1 / 420, 2 / 399, 1 / 126, 29 / 2000, 21 / 1000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 113 / 2000, 67 / 1000, 69 / 1000, 21 / 250],
        ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 10169 / 20000000, 33897 / 50000000, 11299 / 12500000, 120523 / 100000000, 80349 / 50000000, 42853 / 20000000, 285687 / 100000000, 95229 / 25000000, 31743 / 6250000, 229477 / 25000000],
        B' := 19259 / 20,
        cert := { m := 1925, r := 9 / 10, t := 6 }
      },
      closures := [
        ((4, 14), .pdd (197 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (273 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .pdd (91 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (217 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (67 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (487 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .pdd (27 / 4) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (53 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (107 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (33 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (959 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (377 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (321 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (52 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (16) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (439 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (839 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (143 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (231 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (371 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (83 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (159 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (27) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (199 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (111 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (249 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (95 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (141 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (197 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (44) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (131 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (102 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (569 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (703 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (273 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 348020000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 21 / 2000, 1 / 50, 27 / 1000, 37 / 1000, 89 / 2000, 109 / 2000, 63 / 1000, 67 / 1000, 163 / 2000, 21 / 250, 7 / 80],
        ds := [2267 / 100000000, 7781 / 100000000, 17023 / 50000000, 469 / 781250, 80043 / 100000000, 4269 / 4000000, 142301 / 100000000, 37947 / 20000000, 252981 / 100000000, 337309 / 100000000, 224873 / 50000000, 299831 / 50000000, 15991 / 2000000],
        B' := 23532 / 25,
        cert := { m := 1882, r := 14 / 25, t := 4 }
      },
      closures := [
        ((3, 16), .pdd (223 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .pdd (139 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (273 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (18 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .pdd (459 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (117 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (87 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (137 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 10), .pdd (309 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (119 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (709 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (51 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (139 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (211 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (143 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (11) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (82 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (118 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (109 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (419 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (71 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (219 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (163 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (401 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (921 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (177 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (30) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (231 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (52 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (24) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (461 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (78) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (527 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (79 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (363 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (697 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (71 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (212 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (488 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 5), .pdd (159 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (361 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (108) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 39854000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 13 / 1000, 23 / 1000, 31 / 1000, 179 / 4000, 53 / 1000, 123 / 2000, 67 / 1000, 83 / 1000, 21 / 250, 97 / 1000, 43 / 400],
        ds := [2267 / 100000000, 9831 / 100000000, 27747 / 50000000, 90593 / 100000000, 120791 / 100000000, 32211 / 20000000, 10737 / 5000000, 3579 / 1250000, 381761 / 100000000, 101803 / 20000000, 678687 / 100000000, 904917 / 100000000, 301639 / 25000000],
        B' := 178581 / 200,
        cert := { m := 1785, r := 81 / 100, t := 6 }
      },
      closures := [
        ((2, 18), .pdd (17 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (58 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (143 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 12), .pdd (43 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (147 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (193 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (491 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (127 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (183 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (257 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (176 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (231 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 9), .pdd (71 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (221 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (637 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (179 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (123 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (161 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (37 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (639 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (199 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (143 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (101 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (138 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 7), .pdd (4) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (401 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (139 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (108 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (311 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (437 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (39 / 4) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (98 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (339 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (527 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (759 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 6), .pdd (583 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (73 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (146 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (253 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (787 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (83 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (83 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (417 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (144) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 5), .pdd (389 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (137 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (137 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (138) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 5), .pdd (71 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (125) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 316000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 1000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 31 / 500, 9 / 125, 83 / 1000, 19 / 200, 433 / 4000, 493 / 4000],
        ds := [2267 / 100000000, 46127 / 100000000, 44297 / 50000000, 59063 / 50000000, 78751 / 50000000, 210003 / 100000000, 70001 / 25000000, 373339 / 100000000, 248893 / 50000000, 132743 / 20000000, 442477 / 50000000, 1179939 / 100000000, 393313 / 25000000],
        B' := 84623 / 100,
        cert := { m := 1692, r := 23 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (181 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 16), .pdd (209 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 17), .pdd (119 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 12), .pdd (237 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 13), .pdd (291 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 14), .pdd (87 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (407 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (469 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 11), .pdd (503 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 12), .pdd (311 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (191 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (457 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (101 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (25 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (31 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (19) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (227 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((8, 7), .pdd (439 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (651 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (89) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (115) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (142) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (175) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 6), .pdd (261 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (873 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (129) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (177) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (228) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (282) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 5), .pdd (867 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (174) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (290) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (431) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (589) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 4), .pdd (539 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 5), .pdd (145) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (291) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (485) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (720) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 4), .pdd (419 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 5), .pdd (225) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (451) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (754) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 2969300000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 31 / 500, 9 / 125, 83 / 1000, 19 / 200, 433 / 4000, 493 / 4000],
        ds := [1959 / 10000000, 3301 / 5000000, 8803 / 10000000, 5869 / 5000000, 15651 / 10000000, 20869 / 10000000, 13913 / 5000000, 18551 / 5000000, 4947 / 1000000, 65961 / 10000000, 21987 / 2500000, 7329 / 625000, 156353 / 10000000],
        B' := 82177 / 100,
        cert := { m := 1643, r := 27 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (169 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((1, 18), .pdd (181 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((1, 19), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 14), .pdd (81 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 15), .pdd (439 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 16), .pdd (118 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_G_i0_r6_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_tgt_twenty_W_G (some B_mid3_twenty_W_G) caps_20_w21_4 chain_20_G_i0_r6 = true := by
  decide +kernel

def chain_20_G_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 4634468000 / 1061,
  Dcell := 1158617,
  W_lo := 1 / 2,
  W_hi := 21 / 4,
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
        Rs := [1 / 420, 2 / 399, 1 / 100, 33 / 2000, 1 / 40, 63 / 2000, 81 / 2000, 47 / 1000, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250],
        ds := [2267 / 100000000, 7781 / 100000000, 14973 / 50000000, 65097 / 100000000, 21699 / 25000000, 7233 / 6250000, 2411 / 1562500, 205739 / 100000000, 274319 / 100000000, 365759 / 100000000, 487679 / 100000000, 1026697 / 100000000],
        B' := 182803 / 200,
        cert := { m := 1828, r := 3 / 100, t := 2 }
      },
      closures := [
        ((3, 16), .pdd (179 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .pdd (113 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (131 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (88 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .pdd (457 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (277 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (409 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (573 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .pdd (77 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (127 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (437 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (691 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (51 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (143 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (57 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (132 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (91 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (72 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (106 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (327 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (679 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (63 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (217 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (343 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (719 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (149 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (277 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (239 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (467 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (119 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (247 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (457 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (15) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (191 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (793 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (111 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (19) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (483 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 2103300000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 39 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 31 / 500, 9 / 125, 83 / 1000, 19 / 200, 43 / 400],
        ds := [2267 / 100000000, 2023 / 10000000, 91489 / 100000000, 60993 / 50000000, 162649 / 100000000, 108433 / 50000000, 57831 / 20000000, 385541 / 100000000, 102811 / 20000000, 685407 / 100000000, 913877 / 100000000, 1218503 / 100000000],
        B' := 42067 / 50,
        cert := { m := 1682, r := 17 / 25, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (209 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 13), .pdd (199 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 14), .pdd (123 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (149 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (353 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 11), .pdd (53 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 12), .pdd (177 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (227 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (141 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (683 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (117 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (33 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (881 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (113 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (14) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 9), .pdd (383 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (111 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (78 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (209 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (134 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (333 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (113 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (86 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (176 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (47) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (603 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 7), .pdd (14) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (239 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (183 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (53) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (747 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (499 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 6), .pdd (69 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (139 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (238 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (364 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (105) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (149) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 6), .pdd (129 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (521 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (446 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (136) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (198) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 5), .pdd (35 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (229 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (185 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (158) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (242) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 5), .pdd (301 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (394 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (159) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (273) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 1467300000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 31 / 500, 9 / 125, 83 / 1000, 19 / 200, 433 / 4000],
        ds := [2249 / 10000000, 6451 / 10000000, 2287 / 2500000, 6099 / 5000000, 3253 / 2000000, 21687 / 10000000, 7229 / 2500000, 7711 / 2000000, 51407 / 10000000, 68543 / 10000000, 91391 / 10000000, 24371 / 2000000],
        B' := 161359 / 200,
        cert := { m := 1613, r := 59 / 100, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (19 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((1, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 14), .pdd (479 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 15), .pdd (513 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 12), .pdd (56 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 13), .pdd (61 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 14), .pdd (66 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((12, 4), .pdd (4210) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 5), .pdd (4740) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (5310) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (5860) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (6370) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_i0_r7_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_tgt_twenty_W_G (some B_mid3_twenty_W_G) caps_20_w21_4 chain_20_G_i0_r7 = true := by
  decide +kernel

def chain_20_G_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 234812928000 / 2273,
  Dcell := 22013712,
  W_lo := 1 / 2,
  W_hi := 21 / 4,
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
        Rs := [1 / 420, 2 / 399, 1 / 80, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 133 / 2000, 67 / 1000, 21 / 250],
        ds := [2267 / 100000000, 7781 / 100000000, 13111 / 25000000, 88983 / 100000000, 29661 / 25000000, 158193 / 100000000, 52731 / 25000000, 17577 / 6250000, 5859 / 1562500, 499969 / 100000000, 1026697 / 100000000],
        B' := 172987 / 200,
        cert := { m := 1729, r := 87 / 100, t := 6 }
      },
      closures := [
        ((3, 15), .pdd (93 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (233 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .pdd (143 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (51 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (171 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (443 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 11), .pdd (64 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (381 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (107 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (717 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 10), .pdd (403 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (323 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (961 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (27 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (181 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (132 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (467 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (15) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (223 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (156 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (517 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (21 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (37 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (297 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (221 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (199 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (921 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (187 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (33) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (529 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (123 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (142 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (288 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (102) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (567 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (33 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (383 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (388 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 12480000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 31 / 500, 9 / 125, 83 / 1000, 19 / 200],
        ds := [639 / 10000000, 3583 / 5000000, 1911 / 2000000, 12741 / 10000000, 4247 / 2500000, 22651 / 10000000, 15101 / 5000000, 4027 / 1000000, 26847 / 5000000, 8949 / 1250000, 2983 / 312500],
        B' := 80197 / 100,
        cert := { m := 1603, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 18), .pdd (41 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((1, 19), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 14), .pdd (139 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 15), .pdd (309 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 16), .pdd (17 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 12), .pdd (119 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 13), .pdd (681 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 14), .pdd (383 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (213 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 11), .pdd (67 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 12), .pdd (157 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (179 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (101 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (139 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (333 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (389 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (89 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (501 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 9), .pdd (266 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (66) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (791 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (923 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (106) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (119) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (921 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (120) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (149) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (178) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (208) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (238) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 7), .pdd (149) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (195) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (254) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (315) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (378) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (441) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 6), .pdd (218) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (297) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (389) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (505) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (627) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (751) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 6), .pdd (408) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (557) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (729) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (947) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (1180) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 5), .pdd (481) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (725) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (988) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (1290) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (1680) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_i0_r8_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_tgt_twenty_W_G (some B_mid3_twenty_W_G) caps_20_w21_4 chain_20_G_i0_r8 = true := by
  decide +kernel

def chain_20_G_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 4780120240000 / 1949,
  Dcell := 418260521,
  W_lo := 1 / 2,
  W_hi := 21 / 4,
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
        Rs := [1 / 420, 13 / 2000, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 31 / 500, 27 / 400, 83 / 1000],
        ds := [2267 / 100000000, 1463 / 10000000, 9199 / 10000000, 123659 / 100000000, 164879 / 100000000, 219839 / 100000000, 293119 / 100000000, 195413 / 50000000, 260551 / 50000000, 466503 / 50000000],
        B' := 8129 / 10,
        cert := { m := 1625, r := 4 / 5, t := 6 }
      },
      closures := [
        ((2, 17), .pdd (7 / 4) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 14), .pdd (209 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (259 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (313 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 12), .pdd (301 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (199 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (507 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (157 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (73 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (429 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (297 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (157 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 9), .pdd (217 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (691 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (51 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (141 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (93 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (237 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (549 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (244 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (78 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (229 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (317 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (419 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 7), .pdd (561 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (117 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (207 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (33) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (243 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (673 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 6), .pdd (131 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (137 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (142 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (101 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (161 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (118) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 6), .pdd (401 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (209 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (217 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (773 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (123) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_i0_r9_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_tgt_twenty_W_G (some B_mid3_twenty_W_G) caps_20_w21_4 chain_20_G_i0_r9 = true := by
  decide +kernel

def chain_20_G_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 1271511983520000 / 3361,
  Dcell := 7946949897,
  W_lo := 1 / 2,
  W_hi := 21 / 4,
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
        Rs := [1 / 420, 21 / 2000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 31 / 500, 9 / 125],
        ds := [2267 / 100000000, 10457 / 25000000, 104201 / 100000000, 27787 / 20000000, 185247 / 100000000, 61749 / 25000000, 329329 / 100000000, 219553 / 50000000, 23419 / 4000000],
        B' := 3989 / 5,
        cert := { m := 1595, r := 3 / 5, t := 6 }
      },
      closures := [
        ((2, 16), .pdd (41 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 17), .pdd (117 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 12), .pdd (111 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 13), .pdd (273 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 14), .pdd (82 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (193 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (447 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 11), .pdd (114 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 12), .pdd (291 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (719 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (216 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (849 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (113 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (29 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (179 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (43 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 9), .pdd (71 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (201 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (269 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (343 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (212 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (509 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (209 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (32) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (227 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (121 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (773 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (477 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 7), .pdd (259 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (222 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (68) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (963 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (128) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (164) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 6), .pdd (127 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (257 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (441 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (135) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (191) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (256) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_i0_r10_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_tgt_twenty_W_G (some B_mid3_twenty_W_G) caps_20_w21_4 chain_20_G_i0_r10 = true := by
  decide +kernel

def chain_20_G_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 9319220711857520000 / 1137,
  Dcell := 116490258898219,
  W_lo := 1 / 2,
  W_hi := 21 / 4,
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
        Rs := [1 / 420, 13 / 2000, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 31 / 500],
        ds := [2267 / 100000000, 1463 / 10000000, 9199 / 10000000, 28217 / 20000000, 198637 / 100000000, 5297 / 2000000, 176567 / 50000000, 235423 / 50000000],
        B' := 21376 / 25,
        cert := { m := 1710, r := 2 / 25, t := 2 }
      },
      closures := [
        ((2, 17), .pdd (169 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 14), .pdd (2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (249 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (151 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 12), .pdd (143 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (19 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (97 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (603 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (137 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (203 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (141 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (749 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (957 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 9), .pdd (81 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (13 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (481 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (67 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (89 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (227 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (509 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (228 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (73 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (217 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (301 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (40) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 7), .pdd (257 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (54 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (97 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (311 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (46) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (639 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 309390000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 31 / 500],
        ds := [2249 / 10000000, 6451 / 10000000, 10467 / 10000000, 3489 / 2500000, 18609 / 10000000, 6203 / 2500000, 33083 / 10000000, 44111 / 10000000],
        B' := 20467 / 25,
        cert := { m := 1637, r := 9 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (127 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((1, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 14), .pdd (341 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 15), .pdd (357 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 12), .pdd (17) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 13), .pdd (179 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 14), .pdd (94 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 11), .pdd (421 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 12), .pdd (223 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (471 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (247 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_G_i0_r11_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_tgt_twenty_W_G (some B_mid3_twenty_W_G) caps_20_w21_4 chain_20_G_i0_r11 = true := by
  decide +kernel

def chain_20_G_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 7456000 / 62493,
  Dcell := 699,
  W_lo := 21 / 4,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168, 2 / 21],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000, 1232869 / 100000000],
    B' := 192929 / 200,
    cert := { m := 1929, r := 29 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 7340900000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 1 / 126, 3 / 200, 9 / 400, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 121 / 2000, 67 / 1000, 147 / 2000, 21 / 250, 2 / 21],
        ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 52953 / 100000000, 14121 / 20000000, 4707 / 5000000, 125521 / 100000000, 83681 / 50000000, 4463 / 2000000, 148767 / 50000000, 49589 / 12500000, 10579 / 2000000, 705267 / 100000000, 235089 / 25000000],
        B' := 187023 / 200,
        cert := { m := 1870, r := 23 / 100, t := 4 }
      },
      closures := [
        ((4, 14), .pdd (193 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (267 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .pdd (71 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (213 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (77 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (443 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .pdd (307 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (307 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (237 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (137 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (197 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (443 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (149 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (23 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (83 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (263 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (247 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (83 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (128 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (227 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (497 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (187 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (313 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (79 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (107 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (117 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (44) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (889 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (241 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (527 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (527 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (197 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (267 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (461 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (172 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 383040000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 21 / 2000, 1 / 50, 57 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 33 / 500, 67 / 1000, 21 / 250, 21 / 250, 23 / 250, 43 / 400],
        ds := [2267 / 100000000, 7781 / 100000000, 17023 / 50000000, 66459 / 100000000, 22153 / 25000000, 2363 / 2000000, 78767 / 50000000, 105023 / 50000000, 140031 / 50000000, 46677 / 12500000, 497889 / 100000000, 165963 / 25000000, 55321 / 6250000, 154597 / 12500000],
        B' := 180311 / 200,
        cert := { m := 1803, r := 11 / 100, t := 2 }
      },
      closures := [
        ((3, 16), .pdd (11 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .pdd (137 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (991 / 500) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (269 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (71 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .pdd (453 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (117 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (167 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (113 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (613 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .pdd (202 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (171 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (523 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (747 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (101 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (137 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (237 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (793 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (121 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (173 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (117 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (124 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (47 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (157 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (241 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (343 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (401 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (181 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (171 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (287 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (439 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (121 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (273 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (517 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (173 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (557 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (163 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (184 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (348 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (84 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (246 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (111) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 5), .pdd (389 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (341 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (997 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 5), .pdd (109 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 6), .pdd (479 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 13360000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 500, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 43 / 400, 117 / 1000],
        ds := [2267 / 100000000, 12131 / 100000000, 59543 / 100000000, 79391 / 100000000, 21171 / 20000000, 7057 / 5000000, 188187 / 100000000, 250917 / 100000000, 83639 / 25000000, 17843 / 4000000, 594767 / 100000000, 793023 / 100000000, 211473 / 20000000, 1409821 / 100000000],
        B' := 174487 / 200,
        cert := { m := 1744, r := 87 / 100, t := 6 }
      },
      closures := [
        ((2, 17), .pdd (169 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 14), .pdd (47 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (47 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (57 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 12), .pdd (57 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (179 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (114 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (142 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (313 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (43 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (281 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (353 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (899 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 9), .pdd (253 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (743 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (51 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (133 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (167 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (213 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (707 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (57 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (167 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (23) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (30) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (377 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 7), .pdd (83 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (76 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (122 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (359 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (493 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (322 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 6), .pdd (191 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (169 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (309 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (497 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (73) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 6), .pdd (74 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (163 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (597 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (96) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (141) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 5), .pdd (91 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (27) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (298 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (109) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (175) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 5), .pdd (78 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (231 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (102) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (187) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 5), .pdd (401 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (119) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (263) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 4), .pdd (78 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 5), .pdd (151 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 6), .pdd (224) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 726360000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 21 / 2000, 21 / 1000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125],
        ds := [2267 / 100000000, 10457 / 25000000, 80183 / 100000000, 106911 / 100000000, 142549 / 100000000, 95033 / 50000000, 126711 / 50000000, 42237 / 12500000, 14079 / 3125000, 120141 / 20000000, 800941 / 100000000, 533961 / 50000000, 177987 / 12500000, 1898529 / 100000000],
        B' := 41217 / 50,
        cert := { m := 1648, r := 17 / 25, t := 6 }
      },
      closures := [
        ((2, 16), .pdd (181 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 17), .pdd (52 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 12), .pdd (107 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 13), .pdd (251 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 14), .pdd (303 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (359 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (419 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 11), .pdd (437 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 12), .pdd (529 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (311 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (749 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((13, 4), .pdd (328 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 5), .pdd (190) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (402) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (696) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 4), .pdd (191 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 5), .pdd (277) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((14, 6), .pdd (585) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 5923000000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000, 17 / 125],
        ds := [1209 / 10000000, 5989 / 10000000, 3993 / 5000000, 10649 / 10000000, 14199 / 10000000, 18933 / 10000000, 5049 / 2000000, 1683 / 500000, 561 / 125000, 59841 / 10000000, 79789 / 10000000, 53193 / 5000000, 141849 / 10000000, 47283 / 2500000],
        B' := 32179 / 40,
        cert := { m := 1608, r := 19 / 20, t := 8 }
      },
      closures := [
        ((1, 18), .pdd (7 / 5) { m := 1648, r := 0, t := 1 } 825 0 0 1),
        ((1, 19), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 14), .pdd (261 / 100) { m := 1648, r := 0, t := 1 } 825 0 0 1),
        ((2, 15), .pdd (73 / 25) { m := 1648, r := 0, t := 1 } 825 0 0 1),
        ((2, 16), .pdd (161 / 50) { m := 1648, r := 0, t := 1 } 825 0 0 1),
        ((2, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 12), .pdd (148 / 25) { m := 1648, r := 0, t := 1 } 825 0 0 1),
        ((3, 13), .pdd (321 / 50) { m := 1648, r := 0, t := 1 } 825 0 0 1),
        ((3, 14), .pdd (36 / 5) { m := 1648, r := 0, t := 1 } 825 0 0 1),
        ((3, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_G_i1_r5_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_tgt_twenty_W_G (some B_mid3_twenty_W_G) caps_20_w10_1 chain_20_G_i1_r5 = true := by
  decide +kernel

def chain_20_G_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 390272000 / 18797,
  Dcell := 60980,
  W_lo := 21 / 4,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63, 13 / 168],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000, 782549 / 100000000],
    B' := 38891 / 40,
    cert := { m := 1944, r := 11 / 20, t := 6 }
  },
  steps := [
    {
      lamPrev := 7895400000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 1 / 126, 29 / 2000, 21 / 1000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 113 / 2000, 67 / 1000, 69 / 1000, 21 / 250],
        ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 10169 / 20000000, 33897 / 50000000, 11299 / 12500000, 120523 / 100000000, 80349 / 50000000, 42853 / 20000000, 285687 / 100000000, 95229 / 25000000, 31743 / 6250000, 229477 / 25000000],
        B' := 47053 / 50,
        cert := { m := 1882, r := 3 / 25, t := 4 }
      },
      closures := [
        ((4, 14), .pdd (197 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (273 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .pdd (91 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (217 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (67 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (487 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .pdd (27 / 4) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (53 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (107 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (33 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (959 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (377 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (321 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (52 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (16) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (439 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (839 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (143 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (231 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (371 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (83 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (159 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (27) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (199 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (111 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (249 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (95 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (141 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (197 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (44) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (131 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (102 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (569 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (703 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (273 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 348020000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 21 / 2000, 1 / 50, 27 / 1000, 37 / 1000, 89 / 2000, 109 / 2000, 63 / 1000, 67 / 1000, 163 / 2000, 21 / 250, 7 / 80],
        ds := [2267 / 100000000, 7781 / 100000000, 17023 / 50000000, 469 / 781250, 80043 / 100000000, 4269 / 4000000, 142301 / 100000000, 37947 / 20000000, 252981 / 100000000, 337309 / 100000000, 224873 / 50000000, 299831 / 50000000, 15991 / 2000000],
        B' := 91939 / 100,
        cert := { m := 1838, r := 39 / 50, t := 6 }
      },
      closures := [
        ((3, 16), .pdd (223 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .pdd (139 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (273 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (18 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .pdd (459 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (117 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (87 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (137 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 10), .pdd (309 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (119 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (709 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (51 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (139 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (211 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (143 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (11) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (82 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (118 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (109 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (419 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (71 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (219 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (163 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (401 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (921 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (177 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (30) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (231 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (52 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (24) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (461 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (78) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (527 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (79 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (363 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (697 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (71 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (212 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (488 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 5), .pdd (159 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (361 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (108) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 39854000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 2000, 13 / 1000, 23 / 1000, 31 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 67 / 1000, 163 / 2000, 21 / 250, 97 / 1000, 43 / 400],
        ds := [2267 / 100000000, 9831 / 100000000, 27747 / 50000000, 90593 / 100000000, 120791 / 100000000, 32211 / 20000000, 10737 / 5000000, 3579 / 1250000, 381761 / 100000000, 101803 / 20000000, 678687 / 100000000, 904917 / 100000000, 301639 / 25000000],
        B' := 174203 / 200,
        cert := { m := 1742, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 18), .pdd (17 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (58 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (143 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 12), .pdd (43 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (147 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (193 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (491 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (127 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (183 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (257 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (176 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (231 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 9), .pdd (71 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (221 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (637 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (179 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (123 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (161 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (37 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (639 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (199 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (143 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (101 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (138 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 7), .pdd (79 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (793 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (137 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (107 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (154 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (433 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (39 / 4) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (98 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (339 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (527 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (759 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 6), .pdd (621 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (31 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (156 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (539 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (839 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (83 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (83 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (417 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (144) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 5), .pdd (389 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (137 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (137 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (138) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 5), .pdd (71 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (125) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 316000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 11 / 1000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000],
        ds := [2267 / 100000000, 46127 / 100000000, 41621 / 50000000, 11099 / 10000000, 147987 / 100000000, 197317 / 100000000, 26309 / 10000000, 350787 / 100000000, 116929 / 25000000, 311811 / 50000000, 103937 / 12500000, 554331 / 50000000, 184777 / 12500000],
        B' := 166239 / 200,
        cert := { m := 1662, r := 39 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (181 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 16), .pdd (209 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 17), .pdd (119 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 12), .pdd (237 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 13), .pdd (291 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 14), .pdd (87 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (407 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (469 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 11), .pdd (503 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 12), .pdd (311 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (191 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (457 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (101 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (25 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (31 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (19) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (227 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((9, 6), .pdd (54) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (451 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (134) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (183) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (236) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (291) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 5), .pdd (951 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (191) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (318) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (472) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (646) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 5), .pdd (163) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (327) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (546) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (810) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 4), .pdd (482 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 5), .pdd (259) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 6), .pdd (520) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((13, 7), .pdd (868) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 5892800000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000, 239 / 2000],
        ds := [1209 / 10000000, 6213 / 10000000, 1657 / 2000000, 11047 / 10000000, 1473 / 1000000, 491 / 250000, 26187 / 10000000, 34917 / 10000000, 46557 / 10000000, 15519 / 2500000, 82769 / 10000000, 110359 / 10000000, 73573 / 5000000],
        B' := 81199 / 100,
        cert := { m := 1623, r := 49 / 50, t := 6 }
      },
      closures := [
        ((1, 18), .pdd (43 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((1, 19), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 14), .pdd (341 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 15), .pdd (187 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 16), .pdd (407 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_G_i1_r6_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_tgt_twenty_W_G (some B_mid3_twenty_W_G) caps_20_w10_1 chain_20_G_i1_r6 = true := by
  decide +kernel

def chain_20_G_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 7415148800 / 9423,
  Dcell := 1158617,
  W_lo := 21 / 4,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210, 4 / 63],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000, 514939 / 100000000],
    B' := 7681 / 8,
    cert := { m := 1920, r := 1 / 4, t := 4 }
  },
  steps := [
    {
      lamPrev := 1174000000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 1 / 100, 33 / 2000, 1 / 40, 63 / 2000, 81 / 2000, 47 / 1000, 109 / 2000, 67 / 1000, 67 / 1000, 21 / 250],
        ds := [2267 / 100000000, 7781 / 100000000, 14973 / 50000000, 65097 / 100000000, 21699 / 25000000, 7233 / 6250000, 2411 / 1562500, 205739 / 100000000, 274319 / 100000000, 365759 / 100000000, 487679 / 100000000, 1026697 / 100000000],
        B' := 7175 / 8,
        cert := { m := 1793, r := 3 / 4, t := 6 }
      },
      closures := [
        ((3, 16), .pdd (179 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .pdd (113 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (131 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (88 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .pdd (457 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (277 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (409 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (573 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .pdd (77 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (127 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (437 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (691 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (51 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (143 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (57 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (132 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (91 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (72 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (106 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (327 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (679 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (63 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (217 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (343 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (719 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (149 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (277 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (239 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (467 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (119 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (247 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (457 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (15) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (191 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (793 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (111 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (19) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (483 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 2103300000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 3 / 400, 39 / 2000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000],
        ds := [2267 / 100000000, 2023 / 10000000, 87681 / 100000000, 116909 / 100000000, 155879 / 100000000, 207839 / 100000000, 277119 / 100000000, 92373 / 25000000, 492657 / 100000000, 656877 / 100000000, 875837 / 100000000, 1167783 / 100000000],
        B' := 16569 / 20,
        cert := { m := 1656, r := 9 / 10, t := 6 }
      },
      closures := [
        ((2, 17), .pdd (209 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 13), .pdd (199 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 14), .pdd (123 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (149 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (353 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 11), .pdd (53 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 12), .pdd (177 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (227 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (141 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (683 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (117 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (33 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (881 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (113 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (14) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 9), .pdd (383 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (111 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (78 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (209 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (134 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (333 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (113 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (86 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (176 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (47) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (603 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 7), .pdd (141 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (121 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (37) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (268 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (378 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (101) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 6), .pdd (71 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (144 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (246 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (376 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (109) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (154) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 6), .pdd (55 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (278 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (951 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (145) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (211) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 5), .pdd (96 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (251 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (101) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (174) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (265) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 5), .pdd (329 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (861 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (174) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((12, 8), .pdd (298) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 2244600000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000, 421 / 4000],
        ds := [2249 / 10000000, 6451 / 10000000, 4319 / 5000000, 5759 / 5000000, 7679 / 5000000, 10239 / 5000000, 5461 / 2000000, 36407 / 10000000, 48543 / 10000000, 2589 / 400000, 86301 / 10000000, 115069 / 10000000],
        B' := 79539 / 100,
        cert := { m := 1590, r := 39 / 50, t := 6 }
      },
      closures := [
        ((1, 17), .pdd (87 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((1, 18), .pdd (37 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((1, 19), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 14), .pdd (43 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 15), .pdd (93 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 12), .pdd (248 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 13), .pdd (109 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 14), .pdd (119 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_G_i1_r7_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_tgt_twenty_W_G (some B_mid3_twenty_W_G) caps_20_w10_1 chain_20_G_i1_r7 = true := by
  decide +kernel

def chain_20_G_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 234812928000 / 7873,
  Dcell := 22013712,
  W_lo := 21 / 4,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231, 11 / 210],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000, 347859 / 100000000],
    B' := 188757 / 200,
    cert := { m := 1887, r := 57 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 114860000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 2 / 399, 1 / 80, 41 / 2000, 61 / 2000, 37 / 1000, 89 / 2000, 109 / 2000, 133 / 2000, 67 / 1000, 21 / 250],
        ds := [2267 / 100000000, 7781 / 100000000, 13111 / 25000000, 88983 / 100000000, 29661 / 25000000, 158193 / 100000000, 52731 / 25000000, 17577 / 6250000, 5859 / 1562500, 499969 / 100000000, 1026697 / 100000000],
        B' := 85251 / 100,
        cert := { m := 1705, r := 1 / 50, t := 2 }
      },
      closures := [
        ((3, 15), .pdd (93 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (233 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .pdd (143 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (51 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (171 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (443 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 11), .pdd (64 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (381 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (107 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (717 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 10), .pdd (403 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (323 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (961 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (27 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (181 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (132 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (467 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (15) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (223 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (156 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (517 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (21 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (37 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (297 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (221 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (199 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (921 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (187 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (33) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (529 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (123 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (142 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (288 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (102) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (567 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (33 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (383 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (388 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 12480000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800, 163 / 2000, 371 / 4000],
        ds := [639 / 10000000, 683 / 1000000, 9107 / 10000000, 12143 / 10000000, 16191 / 10000000, 21589 / 10000000, 14393 / 5000000, 19191 / 5000000, 6397 / 1250000, 13647 / 2000000, 4549 / 500000],
        B' := 15887 / 20,
        cert := { m := 1588, r := 7 / 10, t := 4 }
      },
      closures := [
        ((1, 18), .pdd (41 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((1, 19), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 14), .pdd (139 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 15), .pdd (309 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 16), .pdd (17 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 12), .pdd (119 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 13), .pdd (681 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 14), .pdd (383 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (213 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 11), .pdd (67 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 12), .pdd (157 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (179 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (101 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (139 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (333 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (389 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (89 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (501 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 9), .pdd (266 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (66) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (791 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (923 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (106) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (119) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (921 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (120) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (149) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (178) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (208) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (238) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 7), .pdd (151) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (198) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (257) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (319) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (382) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (446) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 6), .pdd (225) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (307) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (402) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (522) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (648) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (777) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 6), .pdd (435) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (593) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (777) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (1010) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (1250) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 5), .pdd (528) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 6), .pdd (795) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (1080) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (1420) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((11, 9), .pdd (1840) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_i1_r8_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_tgt_twenty_W_G (some B_mid3_twenty_W_G) caps_20_w10_1 chain_20_G_i1_r8 = true := by
  decide +kernel

def chain_20_G_i1_r9 : WIntervalChainRat := {
  r := 9,
  X := 66921683360000 / 59203,
  Dcell := 418260521,
  W_lo := 21 / 4,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28, 10 / 231],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000, 239383 / 100000000],
    B' := 23088 / 25,
    cert := { m := 1847, r := 1 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 7591100000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 13 / 2000, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 27 / 400, 163 / 2000],
        ds := [2267 / 100000000, 1463 / 10000000, 9199 / 10000000, 123659 / 100000000, 164879 / 100000000, 219839 / 100000000, 293119 / 100000000, 195413 / 50000000, 260551 / 50000000, 208579 / 25000000],
        B' := 32251 / 40,
        cert := { m := 1612, r := 11 / 20, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (7 / 4) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 14), .pdd (209 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (259 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (313 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 12), .pdd (301 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (199 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (507 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (157 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (73 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (429 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (297 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (157 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 9), .pdd (217 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (691 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (51 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (141 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (93 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (237 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (549 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (244 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (78 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (229 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (317 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (419 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 7), .pdd (142 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (59 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (21) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (167 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (491 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (681 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 6), .pdd (131 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (137 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (142 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (101 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (161 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (118) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 6), .pdd (171 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 7), .pdd (223 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (463 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (823 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((10, 10), .pdd (131) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_i1_r9_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_tgt_twenty_W_G (some B_mid3_twenty_W_G) caps_20_w10_1 chain_20_G_i1_r9 = true := by
  decide +kernel

def chain_20_G_i1_r10 : WIntervalChainRat := {
  r := 10,
  X := 1271511983520000 / 33601,
  Dcell := 7946949897,
  W_lo := 21 / 4,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273, 1 / 28],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000, 20837 / 12500000],
    B' := 22457 / 25,
    cert := { m := 1796, r := 14 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 345270000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 21 / 2000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000, 57 / 800],
        ds := [2267 / 100000000, 10457 / 25000000, 50997 / 50000000, 135993 / 100000000, 7253 / 4000000, 241767 / 100000000, 80589 / 25000000, 26863 / 6250000, 286539 / 50000000],
        B' := 31051 / 40,
        cert := { m := 1552, r := 11 / 20, t := 6 }
      },
      closures := [
        ((2, 16), .pdd (41 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 17), .pdd (117 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 12), .pdd (111 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 13), .pdd (273 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 14), .pdd (82 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (193 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (447 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 11), .pdd (114 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 12), .pdd (291 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (719 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (216 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (849 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (113 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (29 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (179 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (43 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 9), .pdd (71 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (201 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (269 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (343 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (212 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (509 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (209 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (32) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (227 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (121 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (773 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (477 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 7), .pdd (131 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (449 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (344 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (973 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (130) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (166) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 6), .pdd (263 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (266 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (456 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (140) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (198) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((9, 11), .pdd (264) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    }
  ]
}

theorem chain_20_G_i1_r10_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_tgt_twenty_W_G (some B_mid3_twenty_W_G) caps_20_w10_1 chain_20_G_i1_r10 = true := by
  decide +kernel

def chain_20_G_i1_r11 : WIntervalChainRat := {
  r := 11,
  X := 18638441423715040000 / 22737,
  Dcell := 116490258898219,
  W_lo := 21 / 4,
  W_hi := 10,
  initRow := {
    Rs := [1 / 420, 2 / 399, 1 / 126, 4 / 357, 5 / 336, 2 / 105, 1 / 42, 8 / 273],
    ds := [2267 / 100000000, 7781 / 100000000, 15143 / 100000000, 12509 / 50000000, 38357 / 100000000, 56541 / 100000000, 10203 / 12500000, 116721 / 100000000],
    B' := 18683 / 20,
    cert := { m := 1868, r := 3 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 8436600000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 420, 13 / 2000, 33 / 2000, 1 / 40, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000],
        ds := [2267 / 100000000, 1463 / 10000000, 9199 / 10000000, 28217 / 20000000, 24591 / 12500000, 52461 / 20000000, 17487 / 5000000, 466321 / 100000000],
        B' := 4162 / 5,
        cert := { m := 1664, r := 4 / 5, t := 6 }
      },
      closures := [
        ((2, 17), .pdd (169 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 14), .pdd (2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .pdd (249 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 16), .pdd (151 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 12), .pdd (143 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (19 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (97 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .pdd (603 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((5, 10), .pdd (137 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (203 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (141 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (749 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .pdd (957 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((5, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((6, 9), .pdd (81 / 20) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (13 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (481 / 50) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (67 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (89 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((6, 14), .pdd (227 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (509 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (228 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (73 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (217 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (301 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((7, 13), .pdd (40) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 7), .pdd (26 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 8), .pdd (109 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (98 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (157 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (93 / 2) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((8, 12), .pdd (647 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 321570000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 400, 59 / 4000, 89 / 4000, 59 / 2000, 37 / 1000, 179 / 4000, 53 / 1000, 247 / 4000],
        ds := [2249 / 10000000, 6451 / 10000000, 10377 / 10000000, 13837 / 10000000, 369 / 200000, 123 / 50000, 32801 / 10000000, 8747 / 2000000],
        B' := 79617 / 100,
        cert := { m := 1592, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (63 / 25) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((1, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((1, 19), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 14), .pdd (27 / 4) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 15), .pdd (707 / 100) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((2, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((2, 18), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 12), .pdd (84 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 13), .pdd (177 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 14), .pdd (93 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((3, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1645, r := 0, t := 1 }),
        ((3, 17), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 11), .pdd (208 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 12), .pdd (441 / 10) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (233 / 5) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .pdd (49) { m := 1656, r := 0, t := 1 } 828 0 0 1),
        ((4, 15), .dmax { m := 1645, r := 0, t := 1 }),
        ((4, 16), .dmax { m := 1645, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_20_G_i1_r11_ok :
    checkWIntervalChainRat 20 (GcdShiftGen.dmaxTable 20) StagedCells.sharpM_20 NQ_twenty_W_G facsBase20
      B_tgt_twenty_W_G (some B_mid3_twenty_W_G) caps_20_w10_1 chain_20_G_i1_r11 = true := by
  decide +kernel

private def Wlo_20_G (iv : Fin 2) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | _ => 21 / 4

private def Whi_20_G (iv : Fin 2) : ℚ :=
  match iv.1 with
  | 0 => 21 / 4
  | _ => 10

private def capsOf_20_G (iv : Fin 2) : List ℚ :=
  match iv.1 with
  | 0 => caps_20_w21_4
  | _ => caps_20_w10_1

private def chainOf_20_G (iv : Fin 2) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | 0, 0 => chain_20_G_i0_r5
  | 0, 1 => chain_20_G_i0_r6
  | 0, 2 => chain_20_G_i0_r7
  | 0, 3 => chain_20_G_i0_r8
  | 0, 4 => chain_20_G_i0_r9
  | 0, 5 => chain_20_G_i0_r10
  | 0, _ => chain_20_G_i0_r11
  | _, 0 => chain_20_G_i1_r5
  | _, 1 => chain_20_G_i1_r6
  | _, 2 => chain_20_G_i1_r7
  | _, 3 => chain_20_G_i1_r8
  | _, 4 => chain_20_G_i1_r9
  | _, 5 => chain_20_G_i1_r10
  | _, _ => chain_20_G_i1_r11

private def ivList_20_G : List (Fin 2) := List.finRange 2

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` Endpoint for `n = 20` (`k = 21`):**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 20 GenumCaps.genumCaps20` (Stage 1 `FastGenum` plugs in as a one-liner),
ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_twenty_multirank_W_G_of_primeDivs
    (hprev : ∀ m < 20, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 20 GenumCaps.genumCaps20)
    (hprime_divs : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_twenty_W_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 20 ((1 : ℝ) / (20 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_twenty_W_G primes_twenty_W_G
    823 1 5 100 modulus_twenty_W_G primes_twenty_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_twenty_W_G.toFinset, q) = NQ_twenty_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_twenty_W_G_eq.symm)
  have hlog_ge : (B_tgt_twenty_W_G : ℝ) ≤ Real.log ((232792560 * NQ_twenty_W_G : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 20 → ℕ, IsCounterexample v → IsPrimitive v →
      232792560 * NQ_twenty_W_G ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_20_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 20) (M := 128)
    (by omega) hprev
    (D := 232792560) (N_Q := NQ_twenty_W_G) (Q := primes_twenty_W_G.toFinset) (facs := facsBase20)
    (tab := GcdShiftGen.dmaxTable 20) (Mn := StagedCells.sharpM_20)
    (B_tgt := B_tgt_twenty_W_G) (B_prior := (some B_mid3_twenty_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_20_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_twenty_W_G_m3 hprev hgenum hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_20_ok sharpM_20_bound_staged
    ivList_20_G Wlo_20_G Whi_20_G capsOf_20_G (fun _ => Fin 7) chainOf_20_G
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (21 / 4 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_20_G], by norm_num [Wlo_20_G]; linarith, by norm_num [Whi_20_G]; linarith⟩
    · push Not at h0
      exact ⟨⟨1, by omega⟩, by simp [ivList_20_G], by norm_num [Wlo_20_G]; linarith, by norm_num [Whi_20_G]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk <;> interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
    have hpart := exists_dual_basis_genum_20 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_20_zero_4 a hra ha_le; omega
      · have hrow : effCapG_20 5 a ≤ 699 := effCapG_20_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_20_G iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_20_G iv ⟨0, by omega⟩).Dcell = 699 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 6 a ≤ 60980 := effCapG_20_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_20_G iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_20_G iv ⟨1, by omega⟩).Dcell = 60980 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 7 a ≤ 1158617 := effCapG_20_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_20_G iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_20_G iv ⟨2, by omega⟩).Dcell = 1158617 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 8 a ≤ 22013712 := effCapG_20_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_20_G iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_20_G iv ⟨3, by omega⟩).Dcell = 22013712 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 9 a ≤ 418260521 := effCapG_20_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_20_G iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_20_G iv ⟨4, by omega⟩).Dcell = 418260521 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 10 a ≤ 7946949897 := effCapG_20_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_20_G iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_20_G iv ⟨5, by omega⟩).Dcell = 7946949897 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_20 11 a ≤ 116490258898219 := effCapG_20_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_20_G iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_20_G iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 20) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 20) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_20_G iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      have hDc_eq : (chainOf_20_G iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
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
      · rw [show chainOf_20_G ⟨0, hiv⟩ ⟨0, hck⟩ = chain_20_G_i0_r5 from rfl]; dsimp only [chain_20_G_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (65073 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G ⟨0, hiv⟩ ⟨1, hck⟩ = chain_20_G_i0_r6 from rfl]; dsimp only [chain_20_G_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (10529 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G ⟨0, hiv⟩ ⟨2, hck⟩ = chain_20_G_i0_r7 from rfl]; dsimp only [chain_20_G_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2122 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G ⟨0, hiv⟩ ⟨3, hck⟩ = chain_20_G_i0_r8 from rfl]; dsimp only [chain_20_G_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (6819 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G ⟨0, hiv⟩ ⟨4, hck⟩ = chain_20_G_i0_r9 from rfl]; dsimp only [chain_20_G_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (13643 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_twenty_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G ⟨0, hiv⟩ ⟨5, hck⟩ = chain_20_G_i0_r10 from rfl]; dsimp only [chain_20_G_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (3361 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G ⟨0, hiv⟩ ⟨6, hck⟩ = chain_20_G_i0_r11 from rfl]; dsimp only [chain_20_G_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (1137 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_20_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_20_G ⟨1, hiv⟩ ⟨0, hck⟩ = chain_20_G_i1_r5 from rfl]; dsimp only [chain_20_G_i1_r5]
        exact MultiRankShapeCert.directW (by omega) (187479 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_20_r5_w21_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G ⟨1, hiv⟩ ⟨1, hck⟩ = chain_20_G_i1_r6 from rfl]; dsimp only [chain_20_G_i1_r6]
        exact MultiRankShapeCert.directW (by omega) (18797 / 4) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_20_r6_w21_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G ⟨1, hiv⟩ ⟨2, hck⟩ = chain_20_G_i1_r7 from rfl]; dsimp only [chain_20_G_i1_r7]
        exact MultiRankShapeCert.directW (by omega) (9423 / 4) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_20_r7_w21_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G ⟨1, hiv⟩ ⟨3, hck⟩ = chain_20_G_i1_r8 from rfl]; dsimp only [chain_20_G_i1_r8]
        exact MultiRankShapeCert.directW (by omega) (23619 / 20) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_20_r8_w21_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G ⟨1, hiv⟩ ⟨4, hck⟩ = chain_20_G_i1_r9 from rfl]; dsimp only [chain_20_G_i1_r9]
        exact MultiRankShapeCert.directW (by omega) (59203 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_20_r9_w21_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G ⟨1, hiv⟩ ⟨5, hck⟩ = chain_20_G_i1_r10 from rfl]; dsimp only [chain_20_G_i1_r10]
        exact MultiRankShapeCert.schurW (by omega) (33601 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_20_r10_w21_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_20_G ⟨1, hiv⟩ ⟨6, hck⟩ = chain_20_G_i1_r11 from rfl]; dsimp only [chain_20_G_i1_r11]
        exact MultiRankShapeCert.schurW (by omega) (22737 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_20_r11_w21_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_20_w21_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_20_G, caps_20_w21_4] using hRle) (by simpa [capsOf_20_G, caps_20_w21_4] using hcap_ne) s hs
      simpa [Whi_20_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_20_w10_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_20_G, caps_20_w10_1] using hRle) (by simpa [capsOf_20_G, caps_20_w10_1] using hcap_ne) s hs
      simpa [Whi_20_G] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_20_G_i0_r5_ok
      · exact chain_20_G_i0_r6_ok
      · exact chain_20_G_i0_r7_ok
      · exact chain_20_G_i0_r8_ok
      · exact chain_20_G_i0_r9_ok
      · exact chain_20_G_i0_r10_ok
      · exact chain_20_G_i0_r11_ok
    · interval_cases ck
      · exact chain_20_G_i1_r5_ok
      · exact chain_20_G_i1_r6_ok
      · exact chain_20_G_i1_r7_ok
      · exact chain_20_G_i1_r8_ok
      · exact chain_20_G_i1_r9_ok
      · exact chain_20_G_i1_r10_ok
      · exact chain_20_G_i1_r11_ok

end LonelyRunner.TwentyOneWCerts.TrackG
