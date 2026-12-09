module

public import LonelyRunner.Sieve.FlagDispatch
public import LonelyRunner.Sieve.StagedCells
public import LonelyRunner.Sieve.SchurShapeWCerts19
public import LonelyRunner.Sieve.RelationCaps
public import LonelyRunner.Sieve.GenumCaps
public import LonelyRunner.Sieve.Bounds20_21

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 20` (`n = 19`) Certificates

Generated deterministically by `scripts/emit_multirank_w_certs.py`.
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 128,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 874.0000`
- **Track `G` (parameterized on `GenumCaps.HasRelationCellCaps 19 GenumCaps.genumCaps19`):** `124` primes `[23..769]`, `ln(D · ∏ Q) = 716.0083 > B_tgt = 715.9800` across `3` `W`-intervals.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.TwentyWCerts.TrackG

open scoped BigOperators Matrix
open LonelyRunner.FlagDispatch
open LonelyRunner.WeightedRounding
open LonelyRunner.SchurShapeW
open LonelyRunner.SchurShapeWCerts
open LonelyRunner.RppWSlice
open LonelyRunner.RelationCaps
open LonelyRunner.GenumCaps

/-! ## §1  Base Parameters (`D = 232792560`, `M_19`) and Profile Row Caps -/

def facsBase19 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]

theorem checkDvdFacs_19_ok : PddWaste.checkDvdFacs 232792560 facsBase19 = true := by
  decide +kernel

private theorem checkDvdFacs_one_ok : PddWaste.checkDvdFacs 1 [] = true := by
  decide +kernel

private theorem baseLcm_19_dvd_ce (v : Fin 19 → ℕ) (hv : IsCounterexample v) :
    232792560 ∣ speedProd v := by
  rw [← baseLcm_nineteen]
  exact WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv

private theorem sharpM_19_bound_staged : ∀ x : ℝ, 0 < x → x ≤ 1 →
    x ^ 2 / (Staged.speedWeight x) ^ 19 ≤ (StagedCells.sharpM_19 : ℝ) := by
  intro x hx0 hx1
  simpa [Staged.speedWeight, WeightedRounding.speedWeight] using StagedCells.sharpM_19_bound x hx0 hx1

private theorem scCap19_P_rowCap_4 : ∀ a, 5 ≤ a → a ≤ 19 → scCap19 4 a ≤ 169 := by
  decide +kernel
private theorem scCap19_P_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 19 → scCap19 5 a ≤ 3210 := by
  decide +kernel
private theorem scCap19_P_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 19 → scCap19 6 a ≤ 54561 := by
  decide +kernel
private theorem scCap19_P_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 19 → scCap19 7 a ≤ 927536 := by
  decide +kernel
private theorem scCap19_P_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 19 → scCap19 8 a ≤ 15785469 := by
  decide +kernel
private theorem scCap19_P_rowCap_9 : ∀ a, 10 ≤ a → a ≤ 19 → scCap19 9 a ≤ 353122442 := by
  decide +kernel
private theorem scCap19_P_rowCap_10 : ∀ a, 11 ≤ a → a ≤ 19 → scCap19 10 a ≤ 11209239359 := by
  decide +kernel
private theorem scCap19_P_rowCap_11 : ∀ a, 12 ≤ a → a ≤ 19 → scCap19 11 a ≤ 116490258898219 := by
  decide +kernel

private theorem schurWJensen_19_r10_w1_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1277 / 50 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 8, shapeQ (u ⟨10 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 10) (by omega) (by omega) (by omega)
    (W_lo := (1 / 2 : ℚ)) (H_val := (1277 / 50 : ℚ))
    (u0Num := 0) (u0Den := 1) (s2_lo_num := 1) (s2_lo_den := 1) (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW

private theorem schurWJensen_19_r11_w1_2 :
    ∀ (u : Fin 19 → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →
      ((1 / 2 : ℚ) : ℝ) ≤ totalW u →
      ((1703 / 100 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / 19) ≤
        (∑ i : Fin 19, u i ^ 2) * ∏ j : Fin 7, shapeQ (u ⟨11 + 1 + j.1, by omega⟩) := by
  intro u hu0 hu hW
  exact schur_W_jensen_cert_of_grid (n := 19) (r := 11) (by omega) (by omega) (by omega)
    (W_lo := (1 / 2 : ℚ)) (H_val := (1703 / 100 : ℚ))
    (u0Num := 0) (u0Den := 1) (s2_lo_num := 1) (s2_lo_den := 1) (R_lo_num := 1) (R_lo_den := 1)
    botGridOk_19_c1 (by decide +kernel) u hu0 hu hW


/-- Unconditional `H₀ = 1971` `r = 0` shape inequality for any `n = 19` counterexample,
reusing the exact Bernstein brackets of `Bounds20_21.lean` (`ellipsoid_speed_product_bound_nineteen`). -/
theorem h0_shape_nineteen_1971 (v : Fin 19 → ℕ) (hv : IsCounterexample v)
    (k₀ : Fin 19) (hmax : ∀ k, v k ≤ v k₀) :
    let u : Fin 19 → ℝ := fun i => (v i : ℝ) / (v k₀ : ℝ)
    let q : Fin 19 → ℝ := fun i => Staged.speedWeight (u i)
    ((1971 : ℚ) : ℝ) * (∏ i : Fin 19, u i) ^ ((2 : ℝ) / (19 : ℝ)) ≤
      (∑ i : Fin 19, u i ^ 2 / q i) * (∏ i : Fin 19, q i) := by
  refine h0_shape_of_ellipsoid_certs (n := 19) (K := 11) (p₁ := 189) (p₂ := 4) (pm := 1)
    (Cm := 23449921198539161225335842628111918) (Cp := 250082840629642487284285914985192934044704839838404907356025215560570520851743635) (H₀ := 1971)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) hmid_nineteen hpair_nineteen (by norm_num)
    hv.1 hv.2 k₀ hmax

/-! ## §2  Unconditional Prime-Free Multi-Rank Log Bound (`< 874.0000`) -/

def B_pf_nineteen_W : ℚ := 874

def caps_19_w19_2_pairs : List (ℕ × ℕ) :=
  [(1, 125), (2, 125), (3, 125), (127, 4000), (159, 4000), (193, 4000), (23, 400), (67, 1000), (31, 400), (357, 4000), (51, 500), (233, 2000), (533, 4000), (613, 4000), (711, 4000), (419, 2000), (1017, 4000), (0, 1)]
def caps_19_w19_2 : List ℚ := ratCapsToList caps_19_w19_2_pairs
theorem caps_19_w19_2_ok : checkRatCapsNat 19 128 19 2 caps_19_w19_2_pairs = true := by
  decide +kernel

def chain_19_pf_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 976144 / 2747,
  Dcell := 169,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40, 13 / 140, 7 / 60],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000, 1198859 / 100000000, 399053 / 20000000],
    B' := 88839 / 100,
    cert := { m := 1776, r := 39 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 28142000000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 23 / 2000, 3 / 200, 3 / 200, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40, 13 / 140, 7 / 60],
        ds := [1151 / 10000000, 307 / 2000000, 2047 / 10000000, 273 / 1000000, 3641 / 10000000, 1451 / 2000000, 17 / 16000, 1931 / 1250000, 4499 / 2000000, 16527 / 5000000, 49377 / 10000000, 75609 / 10000000, 23977 / 2000000, 99763 / 5000000],
        B' := 43681 / 50,
        cert := { m := 1747, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1748, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1748, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1748, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1748, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1748, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1748, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1748, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1748, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1748, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1748, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_pf_i0_r4_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 1 []
      B_pf_nineteen_W none caps_19_w19_2 chain_19_pf_i0_r4 = true := by
  decide +kernel

def chain_19_pf_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 463524000 / 55229,
  Dcell := 3210,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40, 13 / 140],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000, 1198859 / 100000000],
    B' := 22031 / 25,
    cert := { m := 1762, r := 12 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 10666000000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 23 / 2000, 3 / 200, 3 / 200, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40, 13 / 140],
        ds := [1151 / 10000000, 307 / 2000000, 2047 / 10000000, 273 / 1000000, 3641 / 10000000, 1451 / 2000000, 17 / 16000, 1931 / 1250000, 4499 / 2000000, 16527 / 5000000, 49377 / 10000000, 75609 / 10000000, 23977 / 2000000],
        B' := 86647 / 100,
        cert := { m := 1732, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1748, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1748, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1748, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1748, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1748, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1748, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1748, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1748, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1748, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1748, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_pf_i0_r5_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 1 []
      B_pf_nineteen_W none caps_19_w19_2 chain_19_pf_i0_r5 = true := by
  decide +kernel

def chain_19_pf_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 7878608400 / 44261,
  Dcell := 54561,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000],
    B' := 86823 / 100,
    cert := { m := 1736, r := 23 / 50, t := 4 }
  },
  steps := []
}

theorem chain_19_pf_i0_r6_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 1 []
      B_pf_nineteen_W none caps_19_w19_2 chain_19_pf_i0_r6 = true := by
  decide +kernel

def chain_19_pf_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 133936198400 / 35347,
  Dcell := 927536,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000],
    B' := 21272 / 25,
    cert := { m := 1701, r := 19 / 25, t := 4 }
  },
  steps := []
}

theorem chain_19_pf_i0_r7_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 1 []
      B_pf_nineteen_W none caps_19_w19_2 chain_19_pf_i0_r7 = true := by
  decide +kernel

def chain_19_pf_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 75980724120 / 937,
  Dcell := 15785469,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000],
    B' := 82953 / 100,
    cert := { m := 1659, r := 3 / 50, t := 2 }
  },
  steps := []
}

theorem chain_19_pf_i0_r8_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 1 []
      B_pf_nineteen_W none caps_19_w19_2 chain_19_pf_i0_r8 = true := by
  decide +kernel

def chain_19_pf_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 25495440312400 / 11127,
  Dcell := 353122442,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000],
    B' := 807,
    cert := { m := 1614, r := 0, t := 1 }
  },
  steps := []
}

theorem chain_19_pf_i0_r9_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 1 []
      B_pf_nineteen_W none caps_19_w19_2 chain_19_pf_i0_r9 = true := by
  decide +kernel

def chain_19_pf_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 809307081719800 / 1277,
  Dcell := 11209239359,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000],
    B' := 1605 / 2,
    cert := { m := 1605, r := 0, t := 1 }
  },
  steps := []
}

theorem chain_19_pf_i0_r10_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 1 []
      B_pf_nineteen_W none caps_19_w19_2 chain_19_pf_i0_r10 = true := by
  decide +kernel

def chain_19_pf_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 16821193384902823600 / 1703,
  Dcell := 116490258898219,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000],
    B' := 20818 / 25,
    cert := { m := 1665, r := 11 / 25, t := 4 }
  },
  steps := []
}

theorem chain_19_pf_i0_r11_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 1 []
      B_pf_nineteen_W none caps_19_w19_2 chain_19_pf_i0_r11 = true := by
  decide +kernel

private def Wlo_19_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_19_pf (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 19 / 2

private def capsOf_19_pf (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_19_w19_2

private def chainOf_19_pf (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_19_pf_i0_r4
  | _, 1 => chain_19_pf_i0_r5
  | _, 2 => chain_19_pf_i0_r6
  | _, 3 => chain_19_pf_i0_r7
  | _, 4 => chain_19_pf_i0_r8
  | _, 5 => chain_19_pf_i0_r9
  | _, 6 => chain_19_pf_i0_r10
  | _, _ => chain_19_pf_i0_r11

private def ivList_19_pf : List (Fin 1) := List.finRange 1

/-- **Unconditional Prime-Free Multi-Rank `W`-Sliced Log Bound for `n = 19` (`k = 20`):**
Proves `Real.log (speedProd v : ℝ) < 874.0000` with ZERO `GenumCaps` and ZERO `hcell`/`hcoloop`. -/
theorem log_speedProd_lt_nineteen_multirank_W
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 19 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_pf_nineteen_W : ℝ) := by
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 19) (M := 128)
    (by omega) hprev v hv hprim
    (D := 1) (N_Q := 1) (Q := ∅) (facs := [])
    (tab := GcdShiftGen.dmaxTable 19) (Mn := StagedCells.sharpM_19)
    (B_mid := B_pf_nineteen_W) (B_prior := none)
    (by omega) (by intro q hq; simp at hq) (by simp)
    checkDvdFacs_one_ok (by simp) GcdShiftGen.checkDmaxTable_19_ok sharpM_19_bound_staged
    (fun _ h => by cases h)
    ivList_19_pf Wlo_19_pf Whi_19_pf capsOf_19_pf (fun _ => Fin 8) chainOf_19_pf
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_19_pf], by norm_num [Wlo_19_pf]; linarith, by norm_num [Whi_19_pf]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hδ : (14 : ℝ) / 3 ≤ rieszDelta 19 := by
      have h := LonelyRunner.rieszDelta_nineteen_ge; push_cast at h; linarith
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge4
      (n := 19) (r_hi := 11) (by omega) hδ
      scCap19 116490258898219 (by decide) hprev hv
      (fun r a hr_lo hr_hi hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap19 hr_lo (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr_lo, hr_hi, hra, ha_le, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap19 r a ≤ (chainOf_19_pf iv ⟨r - 4, by omega⟩).Dcell := by
        rcases iv with ⟨ivk, hiv⟩
        interval_cases r
        · have hrow : scCap19 4 a ≤ 169 := scCap19_P_rowCap_4 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap19 5 a ≤ 3210 := scCap19_P_rowCap_5 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap19 6 a ≤ 54561 := scCap19_P_rowCap_6 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap19 7 a ≤ 927536 := scCap19_P_rowCap_7 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap19 8 a ≤ 15785469 := scCap19_P_rowCap_8 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap19 9 a ≤ 353122442 := scCap19_P_rowCap_9 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap19 10 a ≤ 11209239359 := scCap19_P_rowCap_10 a hra ha_le
          interval_cases ivk ; exact hrow
        · have hrow : scCap19 11 a ≤ 116490258898219 := scCap19_P_rowCap_11 a hra ha_le
          interval_cases ivk ; exact hrow
      have hr_eq : (chainOf_19_pf iv ⟨r - 4, by omega⟩).r = r := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases r <;> (interval_cases ivk; rfl)
      refine ⟨⟨r - 4, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 19) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOf_19_pf iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_19_pf iv ⟨7, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨7, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_19_pf ⟨0, hiv⟩ ⟨0, hck⟩ = chain_19_pf_i0_r4 from rfl]; dsimp only [chain_19_pf_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2747 / 4) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_pf ⟨0, hiv⟩ ⟨1, hck⟩ = chain_19_pf_i0_r5 from rfl]; dsimp only [chain_19_pf_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (55229 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_pf ⟨0, hiv⟩ ⟨2, hck⟩ = chain_19_pf_i0_r6 from rfl]; dsimp only [chain_19_pf_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (44261 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_pf ⟨0, hiv⟩ ⟨3, hck⟩ = chain_19_pf_i0_r7 from rfl]; dsimp only [chain_19_pf_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (35347 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_pf ⟨0, hiv⟩ ⟨4, hck⟩ = chain_19_pf_i0_r8 from rfl]; dsimp only [chain_19_pf_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2811 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_pf ⟨0, hiv⟩ ⟨5, hck⟩ = chain_19_pf_i0_r9 from rfl]; dsimp only [chain_19_pf_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (11127 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_pf ⟨0, hiv⟩ ⟨6, hck⟩ = chain_19_pf_i0_r10 from rfl]; dsimp only [chain_19_pf_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (1277 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_19_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_pf ⟨0, hiv⟩ ⟨7, hck⟩ = chain_19_pf_i0_r11 from rfl]; dsimp only [chain_19_pf_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (1703 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_19_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_19_w19_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_19_pf, caps_19_w19_2] using hRle) (by simpa [capsOf_19_pf, caps_19_w19_2] using hcap_ne) s hs
      simpa [Whi_19_pf] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_19_pf_i0_r4_ok
      · exact chain_19_pf_i0_r5_ok
      · exact chain_19_pf_i0_r6_ok
      · exact chain_19_pf_i0_r7_ok
      · exact chain_19_pf_i0_r8_ok
      · exact chain_19_pf_i0_r9_ok
      · exact chain_19_pf_i0_r10_ok
      · exact chain_19_pf_i0_r11_ok

/-! ## §4  Track `G` (`GenumCaps.HasRelationCellCaps 19 GenumCaps.genumCaps19`, `124` primes, `B_tgt = 715.9800`) -/

/-- Combined Track `G` relation-rank partition for `n = 19` (`k = 20`):
merges `GenumCaps.HasRelationCellCaps 19 GenumCaps.genumCaps19` (for cells present in `GenumCaps.genumCaps19`,
automatically eliminating `maxg = 0` cells) with `RelationCaps*.rankR_det_le_scCap19` (for all other cells),
plus sharp odd-weight Hadamard overflow `≤ (19) ^ 11` for `R > 11`. -/
private def effCapG_19 (r a : ℕ) : ℕ :=
  match GenumCaps.cellMaxg? GenumCaps.genumCaps19 r a with
  | some m => min (scCap19 r a) m
  | none => scCap19 r a

private theorem exists_dual_basis_genum_19
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 19 GenumCaps.genumCaps19)
    {v : Fin 19 → ℕ} (hv : IsCounterexample v) :
    (∃ (r a : ℕ) (h : Fin r → Fin 19 → ℤ),
      4 ≤ r ∧ r ≤ 11 ∧ r + 1 ≤ a ∧ a ≤ 19 ∧ 0 < effCapG_19 r a ∧
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r, ∑ s : Fin 19, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (effCapG_19 r a : ℝ)) ∨
    (∃ (h : Fin 11 → Fin 19 → ℤ),
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin 11, ∑ s : Fin 19, h k s * (v s : ℤ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ ((116490258898219 : ℕ) : ℝ)) := by
  classical
  have hv_inj : Function.Injective v := injective_of_counterexample_of_prev hprev hv
  have hδ_lo : (14 : ℝ) / 3 ≤ rieszDelta 19 := by
    have h := LonelyRunner.rieszDelta_nineteen_ge; push_cast at h; linarith
  have hδ_pos : 0 < rieszDelta 19 := by linarith
  obtain ⟨R, h_raw, _, hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ := exists_greedy_odd_basis v
  have hriesz_orig := riesz_odd_sub_even_gt_delta (by omega : 2 ≤ 19) hv.1 hv.2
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
        (rieszDelta 19 + (l1Weight h : ℝ)) / (2 : ℝ) ^ l1Weight h :=
      Finset.sum_nonneg fun h _ => div_nonneg (by positivity) (by positivity)
    linarith
  let U : Submodule ℚ (Fin 19 → ℚ) := Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k))
  let S : Finset (Fin 19) := Finset.univ.filter fun s : Fin 19 => ∃ k : Fin R, h_raw k s ≠ 0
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
      let emb : Fin S.card ↪o Fin 19 := S.orderEmbOfFin rfl
      let v_sub : Fin S.card → ℕ := fun i => v (emb i)
      let h_sub : Fin R → Fin S.card → ℤ := fun k i => h_raw k (emb i)
      have hraw_zero_out : ∀ (k : Fin R) (s : Fin 19), s ∉ S → h_raw k s = 0 := by
        intro k s hs; by_contra hne; exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, ⟨k, hne⟩⟩)
      have hspan_zero_out : ∀ {x : Fin 19 → ℤ}, vecQ x ∈ U → ∀ s ∉ S, x s = 0 := by
        intro x hx s hs
        have hq : vecQ x s = 0 := by
          refine Submodule.span_induction (p := fun y _ => y s = 0) ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨k, rfl⟩; simp [vecQ, hraw_zero_out k s hs]
          · simp
          · intro y₁ y₂ _ _ h1 h2; simp [h1, h2]
          · intro c y _ hy; simp [hy]
        exact Int.cast_eq_zero.mp hq
      have hO_zero_out : ∀ {x : Fin 19 → ℤ},
          x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)) → ∀ s ∉ S, x s = 0 :=
        fun hx => hspan_zero_out (hh_span _ hx)
      have hext_restrict : ∀ {x : Fin 19 → ℤ}, (∀ s ∉ S, x s = 0) →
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
      have ha_le : S.card ≤ 19 := (Finset.card_le_univ S).trans (by simp)
      -- First obtain `scCap` bound via support restriction
      have hodd_sum_eq :
          ∑ x ∈ (ternaryRels v).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 19 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x =
          ∑ y ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
            (rieszDelta 19 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y := by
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
            (rieszDelta 19 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y ≤
          ∑ x ∈ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
            (rieszDelta 19 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
        let imgE := ((ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z))).image (extendFromSupport S rfl)
        have hsubE : imgE ⊆ (ternaryRels v).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          rw [Finset.mem_filter] at hy ⊢
          refine ⟨hext_mem_ter.mp hy.1, ?_, by rw [extendFromSupport_l1Weight]; exact hy.2.2⟩
          intro h0; apply hy.2.1; rw [← hrestrict_ext y, h0]; rfl
        have hEq_img :
            ∑ y ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 19 + (l1Weight y : ℝ)) / (2 : ℝ) ^ l1Weight y =
            ∑ x ∈ imgE, (rieszDelta 19 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x := by
          rw [Finset.sum_image (fun y₁ _ y₂ _ h => by rw [← hrestrict_ext y₁, ← hrestrict_ext y₂, h])]
          exact Finset.sum_congr rfl fun y _ => by rw [extendFromSupport_l1Weight]
        rw [hEq_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsubE fun x _ _ => div_nonneg (by positivity) (by positivity)
      have hriesz_sub :
          rieszDelta 19 <
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => Odd (l1Weight z)),
              (rieszDelta 19 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) -
            (∑ x ∈ (ternaryRels v_sub).filter (fun z => z ≠ 0 ∧ Even (l1Weight z)),
              (rieszDelta 19 + (l1Weight x : ℝ)) / (2 : ℝ) ^ l1Weight x) := by linarith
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
      obtain ⟨b_sc, hb_sc_li, hb_sc_v, _, hb_sc_det⟩ := rankR_det_le_scCap19 (by omega) (by omega) hRa ha_le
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
      have hsc_pos : 0 < scCap19 R S.card := by
        have hposR : (0 : ℝ) < (scCap19 R S.card : ℝ) :=
          lt_of_lt_of_le (gramMat_det_pos_of_linearIndependent hb_sc_li) hb_sc_det
        exact_mod_cast hposR
      -- Now combine with `GenumCaps.cellMaxg? GenumCaps.genumCaps19 R S.card`!
      cases hopt : GenumCaps.cellMaxg? GenumCaps.genumCaps19 R S.card with
      | none =>
        refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
          by omega, hle, hRa, ha_le, by simpa [effCapG_19, hopt] using hsc_pos,
          hext_sc.1, hext_sc.2.1, ?_⟩
        simpa [effCapG_19, hopt] using hext_sc.2.2.2.1.trans_le hb_sc_det
      | some m_g =>
        have hmem := GenumCaps.mem_of_cellMaxg?_eq_some hopt
        have hsupp_card : (suppSub (Submodule.span ℚ (Set.range fun k : Fin R => vecQ (h_raw k)))).card = S.card :=
          congrArg Finset.card hS_eq_supp
        obtain ⟨hm_ne0, b_g, hb_g_li, hb_g_v, _, hb_g_det⟩ :=
          hgenum v hv.1 hv_inj hv.2 ⟨R, S.card, m_g⟩ hmem h_raw
            ⟨hh_O, hh_li, hh_mono, hh_span, hh_greedy⟩ hsupp_card
        have hm_pos : 0 < m_g := Nat.pos_of_ne_zero hm_ne0
        have heff_pos : 0 < effCapG_19 R S.card := by
          simp only [effCapG_19, hopt]; exact lt_min hsc_pos hm_pos
        by_cases hcmp : scCap19 R S.card ≤ m_g
        · refine ⟨R, S.card, fun k => extendFromSupport S rfl (b_sc k),
            by omega, hle, hRa, ha_le, heff_pos, hext_sc.1, hext_sc.2.1, ?_⟩
          have hmin : effCapG_19 R S.card = scCap19 R S.card := by
            simp [effCapG_19, hopt, Nat.min_eq_left hcmp]
          rw [hmin]; exact hext_sc.2.2.2.1.trans_le hb_sc_det
        · refine ⟨R, S.card, b_g, by omega, hle, hRa, ha_le, heff_pos, hb_g_li, hb_g_v, ?_⟩
          have hmin : effCapG_19 R S.card = m_g := by
            simp [effCapG_19, hopt, Nat.min_eq_right (Nat.le_of_not_ge hcmp)]
          rw [hmin, ← gramMat_eq_mul_transpose (fun k s => (b_g k s : ℝ))]
          exact hb_g_det
    · right
      let b_tr : Fin 11 → Fin 19 → ℤ := fun k => h_raw ⟨k.1, by omega⟩
      have hb_liQ : LinearIndependent ℚ (fun k : Fin 11 => vecQ (b_tr k)) :=
        hh_li.comp (fun k : Fin 11 => (⟨k.1, by omega⟩ : Fin R))
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      have hb_liR : LinearIndependent ℝ (fun k : Fin 11 => vecR (b_tr k)) :=
        linearIndependent_real_of_rat hb_liQ
      have hb_v : ∀ k : Fin 11, ∑ s : Fin 19, b_tr k s * (v s : ℤ) = 0 :=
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
          have hle_n : l1Weight (b_tr k) ≤ 19 := by
            unfold l1Weight
            calc ∑ s : Fin 19, (b_tr k s).natAbs
                ≤ ∑ _s : Fin 19, 1 := Finset.sum_le_sum fun s _ => by
                    rcases htern s with hs | hs | hs <;> simp [b_tr, hs]
              _ = 19 := by simp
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


private theorem effCapG_19_zero_4 : ∀ a, 5 ≤ a → a ≤ 19 → effCapG_19 4 a = 0 := by
  decide +kernel
private theorem effCapG_19_rowCap_5 : ∀ a, 6 ≤ a → a ≤ 19 → effCapG_19 5 a ≤ 899 := by
  decide +kernel
private theorem effCapG_19_rowCap_6 : ∀ a, 7 ≤ a → a ≤ 19 → effCapG_19 6 a ≤ 54561 := by
  decide +kernel
private theorem effCapG_19_rowCap_7 : ∀ a, 8 ≤ a → a ≤ 19 → effCapG_19 7 a ≤ 927536 := by
  decide +kernel
private theorem effCapG_19_rowCap_8 : ∀ a, 9 ≤ a → a ≤ 19 → effCapG_19 8 a ≤ 15785469 := by
  decide +kernel
private theorem effCapG_19_rowCap_9 : ∀ a, 10 ≤ a → a ≤ 19 → effCapG_19 9 a ≤ 353122442 := by
  decide +kernel
private theorem effCapG_19_rowCap_10 : ∀ a, 11 ≤ a → a ≤ 19 → effCapG_19 10 a ≤ 11209239359 := by
  decide +kernel
private theorem effCapG_19_rowCap_11 : ∀ a, 12 ≤ a → a ≤ 19 → effCapG_19 11 a ≤ 116490258898219 := by
  decide +kernel

def B_tgt_nineteen_W_G : ℚ := 35799 / 50
def primes_nineteen_W_G : List ℕ := [
  23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
  269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
  461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
  571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 691, 709, 719, 739, 743, 751, 757, 761, 769
]
def NQ_nineteen_W_G : ℕ := 390368611361454063122991835958093564958761878461617106800452904829250304275667784633936701821933181115588722303016034185216726593163178746715760512264360067611197826067379524849924081034495661260212265052058874826641256929778299614490411159794165249769952195969205898804766032980426771343000358395113189
def modulus_nineteen_W_G : ℕ := 90874908382477976676802864351784653706276472117488708031870840874637541213111649294462787695084489380841554572048198319024115938442534878185553481996931776900983826596660012081397442629667693293657639324867318741613374402300830599704235909341052801556986582777293122349862425018557977993471691511715890757073840

theorem primes_nineteen_W_G_primeCert_ok :
    StagedCells.checkPrimeCert 232792560 B_tgt_nineteen_W_G primes_nineteen_W_G
      716 0 0 1 modulus_nineteen_W_G = true := by
  decide +kernel

private theorem mod_nineteen_W_G_eq : 232792560 * NQ_nineteen_W_G = modulus_nineteen_W_G := by
  decide +kernel

def B_mid0_nineteen_W_G : ℚ := 875

def chain_19_G_m0_r0 : WIntervalChainRat := {
  r := 0,
  X := 1444 / 1971,
  Dcell := 1,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40, 13 / 140, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000, 1198859 / 100000000, 399053 / 20000000, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
    B' := 45537 / 50,
    cert := { m := 1821, r := 12 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 849770000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 19 / 2000, 3 / 200, 3 / 200, 7 / 400, 47 / 2000, 57 / 2000, 7 / 200, 43 / 1000, 1 / 20, 11 / 180, 3 / 40, 13 / 140, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
        ds := [4899 / 100000000, 18141 / 100000000, 24189 / 100000000, 8063 / 25000000, 43003 / 100000000, 86733 / 100000000, 23129 / 20000000, 41049 / 25000000, 13683 / 6250000, 58381 / 20000000, 493777 / 100000000, 756097 / 100000000, 1198859 / 100000000, 399053 / 20000000, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
        B' := 89611 / 100,
        cert := { m := 1792, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1750, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1750, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1750, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1750, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1750, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1750, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1750, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1750, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1750, r := 0, t := 1 }),
        ((5, 13), .pdd (15200000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((5, 14), .dmax { m := 1750, r := 0, t := 1 }),
        ((6, 12), .pdd (97700000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((6, 13), .pdd (37600000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((7, 11), .pdd (819000000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((7, 12), .pdd (260000000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((8, 10), .pdd (7680000000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((8, 11), .pdd (1880000000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((9, 9), .pdd (90600000000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((9, 10), .pdd (15600000000) { m := 1821, r := 0, t := 1 } 911 0 0 1)
      ]
    },
    {
      lamPrev := 182100000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 200, 23 / 2000, 3 / 200, 3 / 200, 19 / 1000, 53 / 2000, 7 / 200, 81 / 2000, 43 / 1000, 53 / 1000, 11 / 180, 3 / 40, 13 / 140, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
        ds := [999 / 10000000, 389 / 2000000, 1297 / 5000000, 3459 / 10000000, 5439 / 10000000, 9181 / 10000000, 6121 / 5000000, 16323 / 10000000, 4353 / 2000000, 101 / 31250, 21547 / 5000000, 75609 / 10000000, 23977 / 2000000, 99763 / 5000000, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
        B' := 88447 / 100,
        cert := { m := 1768, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1750, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1750, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1750, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1750, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1750, r := 0, t := 1 }),
        ((5, 13), .pdd (5960000) { m := 1792, r := 0, t := 1 } 897 0 0 1),
        ((5, 14), .dmax { m := 1750, r := 0, t := 1 }),
        ((6, 11), .pdd (92400000) { m := 1792, r := 0, t := 1 } 897 4 22 100),
        ((6, 12), .pdd (32000000) { m := 1792, r := 0, t := 1 } 897 0 0 1),
        ((6, 13), .pdd (13200000) { m := 1792, r := 0, t := 1 } 897 0 0 1),
        ((7, 10), .pdd (701000000) { m := 1792, r := 1 / 5, t := 2 } 897 16 556 10000),
        ((7, 11), .pdd (191000000) { m := 1792, r := 0, t := 1 } 897 0 0 1),
        ((7, 12), .pdd (66200000) { m := 1792, r := 0, t := 1 } 897 0 0 1),
        ((8, 9), .pdd (9020000000) { m := 1792, r := 0, t := 1 } 897 4 22 100),
        ((8, 10), .pdd (1770000000) { m := 1792, r := 0, t := 1 } 897 0 0 1),
        ((8, 11), .pdd (484000000) { m := 1792, r := 0, t := 1 } 897 0 0 1),
        ((10, 8), .pdd (398000000000) { m := 1792, r := 0, t := 1 } 897 0 0 1),
        ((10, 9), .pdd (49000000000) { m := 1792, r := 0, t := 1 } 897 0 0 1)
      ]
    },
    {
      lamPrev := 53504000000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 23 / 2000, 3 / 200, 3 / 200, 21 / 1000, 57 / 2000, 7 / 200, 43 / 1000, 101 / 2000, 53 / 1000, 131 / 2000, 3 / 40, 13 / 140, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
        ds := [347 / 2500000, 1851 / 10000000, 617 / 2500000, 3291 / 10000000, 3729 / 5000000, 1243 / 1250000, 13259 / 10000000, 17679 / 10000000, 23573 / 10000000, 31431 / 10000000, 48269 / 10000000, 64359 / 10000000, 23977 / 2000000, 99763 / 5000000, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
        B' := 17549 / 20,
        cert := { m := 1754, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1750, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1750, r := 0, t := 1 }),
        ((5, 12), .pdd (6080000) { m := 1768, r := 9 / 10, t := 2 } 885 1 5 10),
        ((5, 13), .pdd (2660000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((5, 14), .dmax { m := 1750, r := 0, t := 1 }),
        ((6, 11), .pdd (37200000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((6, 12), .pdd (13800000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((6, 13), .pdd (6040000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((8, 9), .pdd (2960000000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((8, 10), .pdd (647000000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((8, 11), .pdd (192000000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((9, 8), .pdd (45800000000) { m := 1768, r := 9 / 10, t := 2 } 885 1 5 10),
        ((9, 9), .pdd (6460000000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((9, 10), .pdd (1410000000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((11, 7), .pdd (2860000000000) { m := 1768, r := 0, t := 1 } 885 1 5 10),
        ((11, 8), .pdd (209000000000) { m := 1768, r := 0, t := 1 } 885 0 0 1)
      ]
    },
    {
      lamPrev := 25551000000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 1 / 80, 3 / 200, 3 / 200, 47 / 2000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 107 / 2000, 131 / 2000, 3 / 40, 13 / 140, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
        ds := [347 / 2500000, 1851 / 10000000, 617 / 2500000, 3291 / 10000000, 7611 / 10000000, 10149 / 10000000, 13533 / 10000000, 4511 / 2500000, 24059 / 10000000, 32079 / 10000000, 11839 / 2500000, 31571 / 5000000, 23977 / 2000000, 99763 / 5000000, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
        B' := 17533 / 20,
        cert := { m := 1753, r := 3 / 10, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1750, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1750, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1750, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1750, r := 0, t := 1 }),
        ((5, 12), .pdd (3300000) { m := 1754, r := 0, t := 1 } 878 1 5 10),
        ((5, 13), .pdd (1490000) { m := 1754, r := 0, t := 1 } 878 0 0 1),
        ((5, 14), .dmax { m := 1750, r := 0, t := 1 }),
        ((9, 8), .pdd (20500000000) { m := 1754, r := 0, t := 1 } 878 0 0 1),
        ((9, 9), .pdd (3140000000) { m := 1754, r := 0, t := 1 } 878 0 0 1),
        ((9, 10), .pdd (730000000) { m := 1754, r := 0, t := 1 } 878 0 0 1),
        ((10, 7), .pdd (837000000000) { m := 1754, r := 9 / 10, t := 2 } 878 2 27 100),
        ((10, 8), .pdd (68100000000) { m := 1754, r := 0, t := 1 } 878 0 0 1),
        ((10, 9), .pdd (10400000000) { m := 1754, r := 0, t := 1 } 878 0 0 1)
      ]
    },
    {
      lamPrev := 23487000000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 13 / 1000, 3 / 200, 3 / 200, 47 / 2000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 27 / 500, 131 / 2000, 3 / 40, 13 / 140, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
        ds := [347 / 2500000, 1851 / 10000000, 617 / 2500000, 3291 / 10000000, 7767 / 10000000, 2589 / 2500000, 863 / 625000, 18411 / 10000000, 24549 / 10000000, 32733 / 10000000, 23217 / 5000000, 61913 / 10000000, 23977 / 2000000, 99763 / 5000000, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
        B' := 21897 / 25,
        cert := { m := 1751, r := 19 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1750, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1750, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1750, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1750, r := 0, t := 1 }),
        ((10, 7), .pdd (743000000000) { m := 1753, r := 0, t := 1 } 877 1 3 10),
        ((10, 8), .pdd (61200000000) { m := 1753, r := 0, t := 1 } 877 0 0 1),
        ((10, 9), .pdd (9450000000) { m := 1753, r := 0, t := 1 } 877 0 0 1)
      ]
    },
    {
      lamPrev := 21643000000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 13 / 1000, 3 / 200, 3 / 200, 47 / 2000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 11 / 200, 131 / 2000, 3 / 40, 13 / 140, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
        ds := [347 / 2500000, 1851 / 10000000, 617 / 2500000, 3291 / 10000000, 1001 / 1250000, 5339 / 5000000, 7119 / 5000000, 2373 / 1250000, 791 / 312500, 27 / 8000, 9 / 2000, 60001 / 10000000, 23977 / 2000000, 99763 / 5000000, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
        B' := 87473 / 100,
        cert := { m := 1749, r := 23 / 50, t := 4 }
      },
      closures := [
        ((10, 7), .pdd (641000000000) { m := 1751, r := 7 / 10, t := 2 } 876 1 1 10),
        ((10, 8), .pdd (53500000000) { m := 1751, r := 0, t := 1 } 876 0 0 1),
        ((10, 9), .pdd (8330000000) { m := 1751, r := 0, t := 1 } 876 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m0_r0_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid0_nineteen_W_G none caps_19_w19_2 chain_19_G_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_nineteen_W_G_m0
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (_hgenum : GenumCaps.HasRelationCellCaps 19 GenumCaps.genumCaps19)
    (hprime_divs : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_nineteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 19 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_nineteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_nineteen_W_G primes_nineteen_W_G
    716 0 0 1 modulus_nineteen_W_G primes_nineteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_nineteen_W_G.toFinset, q) = NQ_nineteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_nineteen_W_G_eq.symm)
  have hdvd : 232792560 * NQ_nineteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_19_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 19) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_nineteen_W_G) (Q := primes_nineteen_W_G.toFinset) (facs := facsBase19)
    (tab := GcdShiftGen.dmaxTable 19) (Mn := StagedCells.sharpM_19)
    (B_mid := B_mid0_nineteen_W_G) (H0 := 1971) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_19_ok hdvd GcdShiftGen.checkDmaxTable_19_ok sharpM_19_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_19_w19_2 chain_19_G_m0_r0
    rfl (by norm_num [chain_19_G_m0_r0]) rfl (by norm_num [chain_19_G_m0_r0])
    (fun k₀ hmax => h0_shape_nineteen_1971 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_19_G_m0_r0, caps_19_w19_2] using rppAllOKWRat_of_checkRatCapsNat caps_19_w19_2_ok j hj1 hjle R hR0
        (by simpa [caps_19_w19_2] using hRle) (by simpa [caps_19_w19_2] using hcap_ne) s hs)
    chain_19_G_m0_r0_ok

def B_mid1_nineteen_W_G : ℚ := 775

def chain_19_G_m1_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 129815600 / 55229,
  Dcell := 899,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40, 13 / 140],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000, 1198859 / 100000000],
    B' := 17383 / 20,
    cert := { m := 1738, r := 3 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 2987000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 11 / 1000, 3 / 200, 47 / 2000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 107 / 2000, 131 / 2000, 3 / 40, 13 / 140],
        ds := [2769 / 100000000, 2907 / 25000000, 8099 / 25000000, 8639 / 20000000, 19031 / 25000000, 101499 / 100000000, 135333 / 100000000, 36089 / 20000000, 120297 / 50000000, 40099 / 12500000, 236783 / 50000000, 315711 / 50000000, 1198859 / 100000000],
        B' := 42481 / 50,
        cert := { m := 1699, r := 6 / 25, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 12), .pdd (1510000) { m := 1738, r := 0, t := 1 } 870 2 4 10),
        ((5, 13), .pdd (768000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 11), .pdd (10000000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((6, 12), .pdd (4180000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((6, 13), .pdd (2120000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((7, 10), .pdd (70700000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((7, 11), .pdd (24200000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((7, 12), .pdd (10100000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((8, 9), .pdd (580000000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((8, 10), .pdd (151000000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((8, 11), .pdd (51800000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((9, 8), .pdd (6150000000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((9, 9), .pdd (1090000000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((9, 10), .pdd (284000000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((10, 7), .pdd (207000000000) { m := 1738, r := 3 / 10, t := 2 } 870 32 265 10000),
        ((10, 8), .pdd (20400000000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((10, 9), .pdd (3610000000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((11, 7), .pdd (331000000000) { m := 1738, r := 0, t := 1 } 870 0 0 1),
        ((11, 8), .pdd (32600000000) { m := 1738, r := 0, t := 1 } 870 0 0 1)
      ]
    },
    {
      lamPrev := 382210000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 23 / 2000, 19 / 1000, 51 / 2000, 7 / 200, 43 / 1000, 13 / 250, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500, 13 / 140],
        ds := [2769 / 100000000, 2907 / 25000000, 1203 / 3125000, 6167 / 10000000, 82227 / 100000000, 27409 / 25000000, 73091 / 50000000, 19491 / 10000000, 259881 / 100000000, 86627 / 25000000, 462011 / 100000000, 742587 / 100000000, 990117 / 100000000],
        B' := 84071 / 100,
        cert := { m := 1681, r := 21 / 50, t := 4 }
      },
      closures := [
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 13), .pdd (89700) { m := 1699, r := 0, t := 1 } 850 1 38 100),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 11), .pdd (884000) { m := 1699, r := 0, t := 1 } 850 1 3 10),
        ((5, 12), .pdd (413000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((5, 13), .pdd (231000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 10), .pdd (4650000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((6, 11), .pdd (1830000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((6, 12), .pdd (857000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((6, 13), .pdd (479000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((7, 9), .pdd (33500000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((7, 10), .pdd (10400000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((7, 11), .pdd (4110000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((7, 12), .pdd (1920000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((8, 8), .pdd (314000000) { m := 1699, r := 0, t := 1 } 850 1 3 10),
        ((8, 9), .pdd (69700000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((8, 10), .pdd (21700000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((8, 11), .pdd (8540000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((10, 7), .pdd (12300000000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((10, 8), .pdd (1640000000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((10, 9), .pdd (364000000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((12, 6), .pdd (870000000000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((12, 7), .pdd (51200000000) { m := 1699, r := 0, t := 1 } 850 0 0 1)
      ]
    },
    {
      lamPrev := 149690000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 125, 23 / 2000, 19 / 1000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 61 / 1000, 131 / 2000, 149 / 2000, 41 / 500, 13 / 140],
        ds := [2769 / 100000000, 21481 / 100000000, 14321 / 50000000, 13509 / 20000000, 4503 / 5000000, 1501 / 1250000, 160107 / 100000000, 213477 / 100000000, 71159 / 25000000, 75903 / 20000000, 506021 / 100000000, 134939 / 20000000, 449797 / 50000000],
        B' := 83259 / 100,
        cert := { m := 1665, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 11), .pdd (408000) { m := 1681, r := 0, t := 1 } 841 0 0 1),
        ((5, 12), .pdd (201000) { m := 1681, r := 0, t := 1 } 841 0 0 1),
        ((5, 13), .pdd (117000) { m := 1681, r := 0, t := 1 } 841 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((8, 8), .pdd (130000000) { m := 1681, r := 0, t := 1 } 841 0 0 1),
        ((8, 9), .pdd (32000000) { m := 1681, r := 0, t := 1 } 841 0 0 1),
        ((8, 10), .pdd (10800000) { m := 1681, r := 0, t := 1 } 841 0 0 1),
        ((8, 11), .pdd (4540000) { m := 1681, r := 0, t := 1 } 841 0 0 1),
        ((9, 7), .pdd (1840000000) { m := 1681, r := 0, t := 1 } 841 1 2 10),
        ((9, 8), .pdd (282000000) { m := 1681, r := 0, t := 1 } 841 0 0 1),
        ((9, 9), .pdd (69300000) { m := 1681, r := 0, t := 1 } 841 0 0 1),
        ((9, 10), .pdd (23300000) { m := 1681, r := 0, t := 1 } 841 0 0 1),
        ((11, 6), .pdd (130000000000) { m := 1681, r := 2 / 5, t := 2 } 841 1 29 100),
        ((11, 7), .pdd (9260000000) { m := 1681, r := 0, t := 1 } 841 0 0 1),
        ((11, 8), .pdd (1420000000) { m := 1681, r := 0, t := 1 } 841 0 0 1)
      ]
    },
    {
      lamPrev := 63706000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 3 / 250, 1 / 50, 57 / 2000, 3 / 80, 91 / 2000, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500, 41 / 500, 13 / 140],
        ds := [2769 / 100000000, 2937 / 12500000, 979 / 3125000, 1349 / 2000000, 44967 / 50000000, 119913 / 100000000, 31977 / 20000000, 213181 / 100000000, 142121 / 50000000, 37899 / 10000000, 12633 / 2500000, 673761 / 100000000, 898349 / 100000000],
        B' := 41551 / 50,
        cert := { m := 1662, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 12), .pdd (54600) { m := 1665, r := 0, t := 1 } 833 1 4 10),
        ((4, 13), .pdd (33200) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 9), .pdd (3240000) { m := 1665, r := 0, t := 1 } 833 1 4 10),
        ((6, 10), .pdd (1180000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((6, 11), .pdd (524000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((6, 12), .pdd (271000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((6, 13), .pdd (165000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((7, 8), .pdd (27100000) { m := 1665, r := 1 / 10, t := 2 } 833 2 2 10),
        ((7, 9), .pdd (7310000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((7, 10), .pdd (2650000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((7, 11), .pdd (1180000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((7, 12), .pdd (611000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((9, 7), .pdd (610000000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((9, 8), .pdd (106000000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((9, 9), .pdd (28600000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((9, 10), .pdd (10400000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((11, 6), .pdd (31200000000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((11, 7), .pdd (2660000000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((11, 8), .pdd (461000000) { m := 1665, r := 0, t := 1 } 833 0 0 1)
      ]
    },
    {
      lamPrev := 53995000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 1 / 80, 21 / 1000, 57 / 2000, 39 / 1000, 47 / 1000, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500, 41 / 500, 13 / 140],
        ds := [2769 / 100000000, 5119 / 20000000, 34127 / 100000000, 67353 / 100000000, 17961 / 20000000, 119741 / 100000000, 31931 / 20000000, 106437 / 50000000, 35479 / 12500000, 378443 / 100000000, 504591 / 100000000, 168197 / 25000000, 897051 / 100000000],
        B' := 82953 / 100,
        cert := { m := 1659, r := 3 / 50, t := 4 }
      },
      closures := [
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 12), .pdd (46500) { m := 1662, r := 0, t := 1 } 832 32 306 10000),
        ((4, 13), .pdd (28500) { m := 1662, r := 0, t := 1 } 832 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 9), .pdd (2630000) { m := 1662, r := 0, t := 1 } 832 8 122 1000),
        ((6, 10), .pdd (966000) { m := 1662, r := 0, t := 1 } 832 0 0 1),
        ((6, 11), .pdd (435000) { m := 1662, r := 0, t := 1 } 832 0 0 1),
        ((6, 12), .pdd (227000) { m := 1662, r := 0, t := 1 } 832 0 0 1),
        ((6, 13), .pdd (139000) { m := 1662, r := 0, t := 1 } 832 0 0 1),
        ((7, 8), .pdd (21600000) { m := 1662, r := 0, t := 1 } 832 32 306 10000),
        ((7, 9), .pdd (5940000) { m := 1662, r := 0, t := 1 } 832 0 0 1),
        ((7, 10), .pdd (2190000) { m := 1662, r := 0, t := 1 } 832 0 0 1),
        ((7, 11), .pdd (986000) { m := 1662, r := 0, t := 1 } 832 0 0 1),
        ((7, 12), .pdd (515000) { m := 1662, r := 0, t := 1 } 832 0 0 1)
      ]
    },
    {
      lamPrev := 46162000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 13 / 1000, 43 / 2000, 57 / 2000, 1 / 25, 97 / 2000, 53 / 1000, 131 / 2000, 27 / 400, 41 / 500, 41 / 500, 13 / 140],
        ds := [2769 / 100000000, 26127 / 100000000, 4837 / 12500000, 16813 / 25000000, 8967 / 10000000, 2989 / 2500000, 79707 / 50000000, 212553 / 100000000, 70851 / 25000000, 377873 / 100000000, 503831 / 100000000, 26871 / 4000000, 8957 / 1000000],
        B' := 82829 / 100,
        cert := { m := 1656, r := 29 / 50, t := 4 }
      },
      closures := [
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 12), .pdd (41200) { m := 1659, r := 0, t := 1 } 830 1 4 10),
        ((4, 13), .pdd (25400) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 9), .pdd (2210000) { m := 1659, r := 0, t := 1 } 830 1 4 10),
        ((6, 10), .pdd (823000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((6, 11), .pdd (375000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((6, 12), .pdd (197000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((6, 13), .pdd (122000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((7, 8), .pdd (17410000) { m := 1659, r := 3 / 50, t := 2 } 830 16 293 10000),
        ((7, 9), .pdd (4880000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((7, 10), .pdd (1820000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((7, 11), .pdd (828000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((7, 12), .pdd (436000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((10, 6), .pdd (13800000000) { m := 1659, r := 0, t := 1 } 830 4 117 1000),
        ((10, 7), .pdd (1260000000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((10, 8), .pdd (229000000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((10, 9), .pdd (64000000) { m := 1659, r := 0, t := 1 } 830 0 0 1)
      ]
    },
    {
      lamPrev := 40488000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 27 / 2000, 11 / 500, 29 / 1000, 41 / 1000, 99 / 2000, 53 / 1000, 131 / 2000, 69 / 1000, 41 / 500, 41 / 500, 13 / 140],
        ds := [2769 / 100000000, 26127 / 100000000, 8799 / 20000000, 33573 / 50000000, 89529 / 100000000, 119373 / 100000000, 31833 / 20000000, 10611 / 5000000, 3537 / 1250000, 1179 / 312500, 503041 / 100000000, 335361 / 50000000, 111787 / 12500000],
        B' := 41361 / 50,
        cert := { m := 1654, r := 11 / 25, t := 4 }
      },
      closures := [
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 12), .pdd (37100) { m := 1656, r := 0, t := 1 } 829 1 7 10),
        ((4, 13), .pdd (23000) { m := 1656, r := 0, t := 1 } 829 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 10), .pdd (384000) { m := 1656, r := 0, t := 1 } 829 1 7 10),
        ((5, 11), .pdd (176000) { m := 1656, r := 0, t := 1 } 829 0 0 1),
        ((5, 12), .pdd (93600) { m := 1656, r := 0, t := 1 } 829 0 0 1),
        ((5, 13), .pdd (58100) { m := 1656, r := 0, t := 1 } 829 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 9), .pdd (1890000) { m := 1656, r := 0, t := 1 } 829 2 35 100),
        ((6, 10), .pdd (714000) { m := 1656, r := 0, t := 1 } 829 0 0 1),
        ((6, 11), .pdd (328000) { m := 1656, r := 0, t := 1 } 829 0 0 1),
        ((6, 12), .pdd (174000) { m := 1656, r := 0, t := 1 } 829 0 0 1),
        ((6, 13), .pdd (108000) { m := 1656, r := 0, t := 1 } 829 0 0 1),
        ((7, 8), .pdd (14800000) { m := 1656, r := 1 / 2, t := 2 } 829 2 35 100),
        ((7, 9), .pdd (4190000) { m := 1656, r := 0, t := 1 } 829 0 0 1),
        ((7, 10), .pdd (1580000) { m := 1656, r := 0, t := 1 } 829 0 0 1),
        ((7, 11), .pdd (727000) { m := 1656, r := 0, t := 1 } 829 0 0 1),
        ((7, 12), .pdd (386000) { m := 1656, r := 0, t := 1 } 829 0 0 1),
        ((10, 6), .pdd (10900000000) { m := 1656, r := 1 / 2, t := 2 } 829 4 17 100),
        ((10, 7), .pdd (1020000000) { m := 1656, r := 0, t := 1 } 829 0 0 1),
        ((10, 8), .pdd (189000000) { m := 1656, r := 0, t := 1 } 829 0 0 1),
        ((10, 9), .pdd (53600000) { m := 1656, r := 0, t := 1 } 829 0 0 1)
      ]
    },
    {
      lamPrev := 36175000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 7 / 500, 9 / 400, 3 / 100, 21 / 500, 101 / 2000, 107 / 2000, 131 / 2000, 141 / 2000, 41 / 500, 41 / 500, 189 / 2000],
        ds := [2769 / 100000000, 26127 / 100000000, 9899 / 20000000, 34743 / 50000000, 11581 / 12500000, 123531 / 100000000, 164709 / 100000000, 219613 / 100000000, 146409 / 50000000, 48803 / 12500000, 260283 / 50000000, 694089 / 100000000, 925453 / 100000000],
        B' := 16457 / 20,
        cert := { m := 1645, r := 7 / 10, t := 4 }
      },
      closures := [
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 12), .pdd (33700) { m := 1654, r := 0, t := 1 } 828 1 7 10),
        ((4, 13), .pdd (21000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 10), .pdd (335000) { m := 1654, r := 2 / 5, t := 2 } 828 4 19 100),
        ((5, 11), .pdd (155000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (82800) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (51700) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 9), .pdd (1650000) { m := 1654, r := 0, t := 1 } 828 2 39 100),
        ((6, 10), .pdd (629000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (291000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (155000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (97100) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (12700000) { m := 1654, r := 0, t := 1 } 828 4 19 100),
        ((7, 9), .pdd (3660000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (1390000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (646000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (345000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((8, 7), .pdd (192000000) { m := 1654, r := 2 / 5, t := 2 } 828 8 97 1000),
        ((8, 8), .pdd (36300000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((8, 9), .pdd (10400000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((8, 10), .pdd (3970000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((8, 11), .pdd (1840000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((10, 6), .pdd (8790000000) { m := 1654, r := 2 / 5, t := 2 } 828 4 19 100),
        ((10, 7), .pdd (840000000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((10, 8), .pdd (158000000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((10, 9), .pdd (45600000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((13, 5), .pdd (2640000000000) { m := 1654, r := 2 / 5, t := 4 } 828 32 243 10000),
        ((13, 6), .pdd (76600000000) { m := 1654, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 22831000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 2000, 3 / 200, 47 / 2000, 33 / 1000, 43 / 1000, 53 / 1000, 117 / 2000, 131 / 2000, 77 / 1000, 41 / 500, 41 / 500, 41 / 400],
        ds := [3599 / 100000000, 25297 / 100000000, 26459 / 50000000, 35279 / 50000000, 47039 / 50000000, 62719 / 50000000, 167251 / 100000000, 111501 / 50000000, 37167 / 12500000, 12389 / 3125000, 264299 / 50000000, 352399 / 50000000, 378187 / 25000000],
        B' := 16281 / 20,
        cert := { m := 1628, r := 1 / 10, t := 2 }
      },
      closures := [
        ((1, 18), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 12), .pdd (24500) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((4, 13), .pdd (15600) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 10), .pdd (207000) { m := 1645, r := 7 / 10, t := 2 } 823 1 1 10),
        ((5, 11), .pdd (98800) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((5, 12), .pdd (54100) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((5, 13), .pdd (34500) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 9), .pdd (1100000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((6, 10), .pdd (436000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((6, 11), .pdd (209000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((6, 12), .pdd (114000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((6, 13), .pdd (72900) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((7, 8), .pdd (7540000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((7, 9), .pdd (2280000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((7, 10), .pdd (903000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((7, 11), .pdd (432000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((7, 12), .pdd (237000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((8, 7), .pdd (93300000) { m := 1645, r := 7 / 10, t := 2 } 823 1 1 10),
        ((8, 8), .pdd (18800000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((8, 9), .pdd (5690000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((8, 10), .pdd (2260000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((8, 11), .pdd (1080000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((10, 6), .pdd (3660000000) { m := 1645, r := 7 / 10, t := 2 } 823 1 1 10),
        ((10, 7), .pdd (384000000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((10, 8), .pdd (77600000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((10, 9), .pdd (23500000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((13, 5), .pdd (896000000000) { m := 1645, r := 7 / 10, t := 2 } 823 1 1 10),
        ((13, 6), .pdd (30000000000) { m := 1645, r := 0, t := 1 } 823 0 0 1)
      ]
    },
    {
      lamPrev := 9044300000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 17 / 2000, 3 / 200, 47 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 131 / 2000, 33 / 500, 41 / 500, 41 / 500, 12 / 125, 53 / 500],
        ds := [4899 / 100000000, 23997 / 100000000, 61093 / 100000000, 87599 / 100000000, 116799 / 100000000, 155733 / 100000000, 41529 / 20000000, 13843 / 5000000, 369147 / 100000000, 123049 / 25000000, 328131 / 50000000, 875017 / 100000000, 116669 / 10000000],
        B' := 79423 / 100,
        cert := { m := 1588, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 10), .pdd (98800) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((5, 11), .pdd (50300) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((5, 12), .pdd (29000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((5, 13), .pdd (19300) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((8, 7), .pdd (26200000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((8, 8), .pdd (6060000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((8, 9), .pdd (2030000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((8, 10), .pdd (871000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((8, 11), .pdd (443000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((9, 6), .pdd (628000000) { m := 1628, r := 0, t := 1 } 815 8 118 1000),
        ((9, 7), .pdd (80000000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((9, 8), .pdd (18500000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((9, 9), .pdd (6190000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((9, 10), .pdd (2660000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((10, 6), .pdd (934000000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((10, 7), .pdd (119000000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((10, 8), .pdd (27500000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((10, 9), .pdd (9210000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((12, 5), .pdd (98800000000) { m := 1628, r := 0, t := 1 } 815 16 59 1000),
        ((12, 6), .pdd (4400000000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((12, 7), .pdd (560000000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((13, 5), .pdd (184000000000) { m := 1628, r := 0, t := 1 } 815 0 0 1),
        ((13, 6), .pdd (8200000000) { m := 1628, r := 0, t := 1 } 815 0 0 1)
      ]
    },
    {
      lamPrev := 1122600000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 23 / 2000, 19 / 1000, 59 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 173 / 2000, 51 / 500, 53 / 500, 53 / 500],
        ds := [1439 / 10000000, 3849 / 10000000, 6527 / 10000000, 8703 / 10000000, 2901 / 2500000, 967 / 625000, 2063 / 1000000, 27507 / 10000000, 36677 / 10000000, 48903 / 10000000, 13041 / 2000000, 86941 / 10000000, 57961 / 5000000],
        B' := 77949 / 100,
        cert := { m := 1558, r := 49 / 50, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 13), .pdd (1080) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 10), .pdd (8610) { m := 1588, r := 0, t := 1 } 795 2 38 100),
        ((4, 11), .pdd (5060) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((4, 12), .pdd (3290) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((4, 13), .pdd (2410) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 9), .pdd (36800) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((5, 10), .pdd (18900) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((5, 11), .pdd (11100) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((5, 12), .pdd (7200) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((5, 13), .pdd (5290) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 8), .pdd (200000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((6, 9), .pdd (84500) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((6, 10), .pdd (43400) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((6, 11), .pdd (25500) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((6, 12), .pdd (16500) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((6, 13), .pdd (12100) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((7, 7), .pdd (1380000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((7, 8), .pdd (433000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((7, 9), .pdd (183000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((7, 10), .pdd (93600) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((7, 11), .pdd (55000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((7, 12), .pdd (35700) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((8, 6), .pdd (14700000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((8, 7), .pdd (2870000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((8, 8), .pdd (903000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((8, 9), .pdd (381000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((8, 10), .pdd (195000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((8, 11), .pdd (115000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((9, 6), .pdd (28800000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((9, 7), .pdd (5630000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((9, 8), .pdd (1770000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((9, 9), .pdd (746000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((9, 10), .pdd (383000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((10, 5), .pdd (695000000) { m := 1588, r := 2 / 5, t := 2 } 795 8 96 1000),
        ((10, 6), .pdd (58900000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((10, 7), .pdd (11500000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((10, 8), .pdd (3620000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((10, 9), .pdd (1530000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((11, 5), .pdd (1080000000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((11, 6), .pdd (91900000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((11, 7), .pdd (18000000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((11, 8), .pdd (5640000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((12, 5), .pdd (2600000000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((12, 6), .pdd (221000000) { m := 1588, r := 0, t := 1 } 795 0 0 1),
        ((12, 7), .pdd (43100000) { m := 1588, r := 0, t := 1 } 795 0 0 1)
      ]
    },
    {
      lamPrev := 237950000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 23 / 2000, 47 / 2000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000],
        ds := [1439 / 10000000, 3849 / 10000000, 10359 / 10000000, 13813 / 10000000, 9209 / 5000000, 12279 / 5000000, 4093 / 1250000, 43659 / 10000000, 58213 / 10000000, 38809 / 5000000, 103491 / 10000000, 137989 / 10000000, 91993 / 5000000],
        B' := 36561 / 50,
        cert := { m := 1462, r := 11 / 25, t := 4 }
      },
      closures := [
        ((3, 12), .pdd (494) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((3, 13), .pdd (390) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 10), .pdd (2680) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((4, 11), .pdd (1750) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((4, 12), .pdd (1240) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((4, 13), .pdd (980) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((10, 5), .pdd (56700000) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((10, 6), .pdd (7770000) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((10, 7), .pdd (2090000) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((10, 8), .pdd (825000) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((10, 9), .pdd (413000) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((12, 4), .pdd (4560000000) { m := 1558, r := 9 / 10, t := 4 } 780 2 255 1000),
        ((12, 5), .pdd (159000000) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((12, 6), .pdd (21800000) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((12, 7), .pdd (5880000) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((13, 4), .pdd (6760000000) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((13, 5), .pdd (237000000) { m := 1558, r := 0, t := 1 } 780 0 0 1),
        ((13, 6), .pdd (32400000) { m := 1558, r := 0, t := 1 } 780 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m1_i0_r5_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid1_nineteen_W_G (some B_mid0_nineteen_W_G) caps_19_w19_2 chain_19_G_m1_i0_r5 = true := by
  decide +kernel

def chain_19_G_m1_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 7878608400 / 44261,
  Dcell := 54561,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000],
    B' := 86823 / 100,
    cert := { m := 1736, r := 23 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 2173300000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 23 / 2000, 3 / 200, 47 / 2000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 53 / 1000, 131 / 2000, 3 / 40],
        ds := [2769 / 100000000, 2907 / 25000000, 8099 / 25000000, 8639 / 20000000, 74587 / 100000000, 1989 / 2000000, 132601 / 100000000, 88401 / 50000000, 29467 / 12500000, 62863 / 20000000, 241347 / 50000000, 80449 / 12500000],
        B' := 1699 / 2,
        cert := { m := 1699, r := 0, t := 1 }
      },
      closures := [
        ((2, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 12), .pdd (1500000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((5, 13), .pdd (766000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 11), .pdd (9310000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((6, 12), .pdd (4140000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((6, 13), .pdd (2120000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((7, 10), .pdd (62200000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((7, 11), .pdd (22500000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((7, 12), .pdd (9990000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((8, 9), .pdd (503000000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((8, 10), .pdd (133000000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((8, 11), .pdd (48100000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((9, 8), .pdd (5230000000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((9, 9), .pdd (942000000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((9, 10), .pdd (250000000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((10, 8), .pdd (17900000000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((10, 9), .pdd (3230000000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((11, 7), .pdd (275000000000) { m := 1736, r := 0, t := 1 } 869 0 0 1),
        ((11, 8), .pdd (27700000000) { m := 1736, r := 0, t := 1 } 869 0 0 1)
      ]
    },
    {
      lamPrev := 302520000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 23 / 2000, 19 / 1000, 51 / 2000, 7 / 200, 43 / 1000, 51 / 1000, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 1203 / 3125000, 6167 / 10000000, 82227 / 100000000, 27409 / 25000000, 73091 / 50000000, 19491 / 10000000, 259881 / 100000000, 86627 / 25000000, 462011 / 100000000, 486701 / 50000000],
        B' := 4177 / 5,
        cert := { m := 1670, r := 4 / 5, t := 6 }
      },
      closures := [
        ((4, 13), .pdd (93500) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 11), .pdd (864000) { m := 1699, r := 0, t := 1 } 850 8 62 1000),
        ((5, 12), .pdd (429000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((5, 13), .pdd (241000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 10), .pdd (4330000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((6, 11), .pdd (1790000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((6, 12), .pdd (890000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((6, 13), .pdd (499000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((7, 9), .pdd (31000000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((7, 10), .pdd (9720000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((7, 11), .pdd (4020000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((7, 12), .pdd (1990000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((8, 8), .pdd (304000000) { m := 1699, r := 0, t := 1 } 850 2 25 100),
        ((8, 9), .pdd (68100000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((8, 10), .pdd (21300000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((8, 11), .pdd (8820000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((10, 7), .pdd (11100000000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((10, 8), .pdd (1500000000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((10, 9), .pdd (337000000) { m := 1699, r := 0, t := 1 } 850 0 0 1),
        ((12, 6), .pdd (773000000000) { m := 1699, r := 0, t := 1 } 850 1 5 10),
        ((12, 7), .pdd (46300000000) { m := 1699, r := 0, t := 1 } 850 0 0 1)
      ]
    },
    {
      lamPrev := 68618000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 3 / 250, 39 / 2000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 131 / 2000, 131 / 2000, 2 / 25, 41 / 500],
        ds := [2769 / 100000000, 2937 / 12500000, 979 / 3125000, 35607 / 50000000, 11869 / 12500000, 126603 / 100000000, 42201 / 25000000, 225073 / 100000000, 150049 / 50000000, 400131 / 100000000, 133377 / 25000000, 142269 / 20000000],
        B' := 20568 / 25,
        cert := { m := 1645, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 12), .pdd (69900) { m := 1670, r := 4 / 5, t := 2 } 836 1 6 10),
        ((4, 13), .pdd (42000) { m := 1670, r := 0, t := 1 } 836 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 11), .pdd (284000) { m := 1670, r := 0, t := 1 } 836 0 0 1),
        ((5, 12), .pdd (154000) { m := 1670, r := 0, t := 1 } 836 0 0 1),
        ((5, 13), .pdd (92300) { m := 1670, r := 0, t := 1 } 836 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((8, 8), .pdd (73700000) { m := 1670, r := 0, t := 1 } 836 0 0 1),
        ((8, 9), .pdd (19400000) { m := 1670, r := 0, t := 1 } 836 0 0 1),
        ((8, 10), .pdd (6920000) { m := 1670, r := 0, t := 1 } 836 0 0 1),
        ((8, 11), .pdd (3170000) { m := 1670, r := 0, t := 1 } 836 0 0 1),
        ((9, 7), .pdd (758000000) { m := 1670, r := 4 / 5, t := 2 } 836 2 3 10),
        ((9, 8), .pdd (127000000) { m := 1670, r := 0, t := 1 } 836 0 0 1),
        ((9, 9), .pdd (33600000) { m := 1670, r := 0, t := 1 } 836 0 0 1),
        ((9, 10), .pdd (12000000) { m := 1670, r := 0, t := 1 } 836 0 0 1),
        ((11, 6), .pdd (44600000000) { m := 1670, r := 4 / 5, t := 4 } 836 8 75 1000),
        ((11, 7), .pdd (3630000000) { m := 1670, r := 0, t := 1 } 836 0 0 1),
        ((11, 8), .pdd (609000000) { m := 1670, r := 0, t := 1 } 836 0 0 1)
      ]
    },
    {
      lamPrev := 18061000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 17 / 2000, 3 / 200, 47 / 2000, 4 / 125, 43 / 1000, 53 / 1000, 57 / 1000, 131 / 2000, 3 / 40, 41 / 500, 41 / 500],
        ds := [4899 / 100000000, 23997 / 100000000, 26459 / 50000000, 35279 / 50000000, 47039 / 50000000, 62719 / 50000000, 167251 / 100000000, 111501 / 50000000, 37167 / 12500000, 12389 / 3125000, 264299 / 50000000, 352399 / 50000000],
        B' := 81291 / 100,
        cert := { m := 1625, r := 41 / 50, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 12), .pdd (25400) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((4, 13), .pdd (16300) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 10), .pdd (203000) { m := 1645, r := 0, t := 1 } 823 1 2 10),
        ((5, 11), .pdd (102000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((5, 12), .pdd (59300) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((5, 13), .pdd (37900) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 9), .pdd (1020000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((6, 10), .pdd (406000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((6, 11), .pdd (204000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((6, 12), .pdd (119000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((6, 13), .pdd (75900) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((7, 8), .pdd (6890000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((7, 9), .pdd (2110000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((7, 10), .pdd (841000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((7, 11), .pdd (422000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((7, 12), .pdd (246000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((8, 7), .pdd (90600000) { m := 1645, r := 2 / 5, t := 2 } 823 1 28 100),
        ((8, 8), .pdd (18500000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((8, 9), .pdd (5660000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((8, 10), .pdd (2260000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((8, 11), .pdd (1130000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((10, 6), .pdd (3560000000) { m := 1645, r := 2 / 5, t := 2 } 823 1 28 100),
        ((10, 7), .pdd (381000000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((10, 8), .pdd (77800000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((10, 9), .pdd (23800000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((11, 6), .pdd (7800000000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((11, 7), .pdd (835000000) { m := 1645, r := 0, t := 1 } 823 0 0 1),
        ((11, 8), .pdd (171000000) { m := 1645, r := 0, t := 1 } 823 0 0 1)
      ]
    },
    {
      lamPrev := 6430600000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 17 / 2000, 3 / 200, 3 / 125, 7 / 200, 43 / 1000, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500, 41 / 500, 191 / 2000],
        ds := [4899 / 100000000, 23997 / 100000000, 61093 / 100000000, 96271 / 100000000, 64181 / 50000000, 3423 / 2000000, 228201 / 100000000, 76067 / 25000000, 405691 / 100000000, 270461 / 50000000, 72123 / 10000000, 24041 / 2500000],
        B' := 39249 / 50,
        cert := { m := 1569, r := 24 / 25, t := 6 }
      },
      closures := [
        ((4, 11), .pdd (22400) { m := 1625, r := 4 / 5, t := 2 } 813 1 9 100),
        ((4, 12), .pdd (13800) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((4, 13), .pdd (9290) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 10), .pdd (85500) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((5, 11), .pdd (46000) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((5, 12), .pdd (28400) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((5, 13), .pdd (19100) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((8, 7), .pdd (21200000) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((8, 8), .pdd (5050000) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((8, 9), .pdd (1730000) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((8, 10), .pdd (754000) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((8, 11), .pdd (406000) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((10, 6), .pdd (727000000) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((10, 7), .pdd (96200000) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((10, 8), .pdd (22900000) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((10, 9), .pdd (7840000) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((12, 5), .pdd (74200000000) { m := 1625, r := 4 / 5, t := 4 } 813 1 9 100),
        ((12, 6), .pdd (3500000000) { m := 1625, r := 0, t := 1 } 813 0 0 1),
        ((12, 7), .pdd (463000000) { m := 1625, r := 0, t := 1 } 813 0 0 1)
      ]
    },
    {
      lamPrev := 339890000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 23 / 2000, 47 / 2000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 53 / 500],
        ds := [1439 / 10000000, 3849 / 10000000, 69 / 78125, 11777 / 10000000, 15703 / 10000000, 10469 / 5000000, 13959 / 5000000, 4653 / 1250000, 49633 / 10000000, 33089 / 5000000, 44119 / 5000000, 117651 / 10000000],
        B' := 74951 / 100,
        cert := { m := 1499, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 12), .pdd (714) { m := 1569, r := 9 / 10, t := 2 } 785 0 0 1),
        ((3, 13), .pdd (550) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 10), .pdd (3750) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((4, 11), .pdd (2470) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((4, 12), .pdd (1790) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((4, 13), .pdd (1380) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 9), .pdd (16200) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((5, 10), .pdd (9110) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((5, 11), .pdd (6000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((5, 12), .pdd (4360) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((5, 13), .pdd (3360) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 8), .pdd (78600) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((6, 9), .pdd (37200) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((6, 10), .pdd (20900) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((6, 11), .pdd (13800) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((6, 12), .pdd (10000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((6, 13), .pdd (7710) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((7, 7), .pdd (463000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((7, 8), .pdd (170000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((7, 9), .pdd (80400) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((7, 10), .pdd (45100) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((7, 11), .pdd (29700) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((7, 12), .pdd (21600) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((8, 6), .pdd (3990000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((8, 7), .pdd (966000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((8, 8), .pdd (354000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((8, 9), .pdd (168000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((8, 10), .pdd (94100) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((8, 11), .pdd (62000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((9, 6), .pdd (7810000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((9, 7), .pdd (1890000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((9, 8), .pdd (694000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((9, 9), .pdd (329000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((9, 10), .pdd (185000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((10, 5), .pdd (122000000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((10, 6), .pdd (14300000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((10, 7), .pdd (3470000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((10, 8), .pdd (1270000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((10, 9), .pdd (603000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((11, 5), .pdd (213000000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((11, 6), .pdd (24900000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((11, 7), .pdd (6040000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((11, 8), .pdd (2210000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((12, 5), .pdd (512000000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((12, 6), .pdd (59800000) { m := 1569, r := 0, t := 1 } 785 0 0 1),
        ((12, 7), .pdd (14500000) { m := 1569, r := 0, t := 1 } 785 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m1_i0_r6_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid1_nineteen_W_G (some B_mid0_nineteen_W_G) caps_19_w19_2 chain_19_G_m1_i0_r6 = true := by
  decide +kernel

def chain_19_G_m1_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 133936198400 / 35347,
  Dcell := 927536,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000],
    B' := 21272 / 25,
    cert := { m := 1701, r := 19 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 279350000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 13 / 2000, 23 / 2000, 19 / 1000, 51 / 2000, 7 / 200, 43 / 1000, 97 / 2000, 53 / 1000, 131 / 2000, 131 / 2000],
        ds := [2769 / 100000000, 883 / 6250000, 8999 / 25000000, 6167 / 10000000, 82227 / 100000000, 27409 / 25000000, 73091 / 50000000, 19491 / 10000000, 259881 / 100000000, 86627 / 25000000, 462011 / 100000000],
        B' := 20481 / 25,
        cert := { m := 1638, r := 12 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 13), .pdd (106000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 11), .pdd (1000000) { m := 1701, r := 7 / 10, t := 2 } 851 1 1 10),
        ((5, 12), .pdd (491000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((5, 13), .pdd (272000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 10), .pdd (4980000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((6, 11), .pdd (2070000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((6, 12), .pdd (1020000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((6, 13), .pdd (564000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((7, 9), .pdd (33700000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((7, 10), .pdd (11200000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((7, 11), .pdd (4650000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((7, 12), .pdd (2280000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((8, 8), .pdd (369000000) { m := 1701, r := 7 / 10, t := 4 } 851 1 1 10),
        ((8, 9), .pdd (85200000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((8, 10), .pdd (28300000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((8, 11), .pdd (11800000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((9, 8), .pdd (969000000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((9, 9), .pdd (224000000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((9, 10), .pdd (74200000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((10, 7), .pdd (11900000000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((10, 8), .pdd (1580000000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((10, 9), .pdd (366000000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((11, 7), .pdd (38500000000) { m := 1701, r := 0, t := 1 } 851 0 0 1),
        ((11, 8), .pdd (5140000000) { m := 1701, r := 0, t := 1 } 851 0 0 1)
      ]
    },
    {
      lamPrev := 9994600000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 17 / 2000, 3 / 200, 47 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 119 / 2000, 131 / 2000, 39 / 500, 41 / 500],
        ds := [4899 / 100000000, 23997 / 100000000, 61093 / 100000000, 96391 / 100000000, 64261 / 50000000, 171363 / 100000000, 45697 / 20000000, 304647 / 100000000, 406197 / 100000000, 135399 / 25000000, 722129 / 100000000],
        B' := 38491 / 50,
        cert := { m := 1539, r := 16 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 12), .pdd (21800) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((4, 13), .pdd (14100) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 10), .pdd (141000) { m := 1638, r := 0, t := 1 } 820 1 7 10),
        ((5, 11), .pdd (73500) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((5, 12), .pdd (43500) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((5, 13), .pdd (28200) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 9), .pdd (745000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((6, 10), .pdd (329000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((6, 11), .pdd (172000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((6, 12), .pdd (102000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((6, 13), .pdd (65900) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((7, 8), .pdd (4630000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((7, 9), .pdd (1540000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((7, 10), .pdd (681000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((7, 11), .pdd (356000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((7, 12), .pdd (211000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((8, 7), .pdd (50600000) { m := 1638, r := 12 / 25, t := 2 } 820 16 47 1000),
        ((8, 8), .pdd (11000000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((8, 9), .pdd (3670000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((8, 10), .pdd (1620000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((8, 11), .pdd (848000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((9, 7), .pdd (121000000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((9, 8), .pdd (26300000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((9, 9), .pdd (8780000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((9, 10), .pdd (3870000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((10, 6), .pdd (1780000000) { m := 1638, r := 0, t := 1 } 820 4 19 100),
        ((10, 7), .pdd (209000000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((10, 8), .pdd (45500000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((10, 9), .pdd (15200000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((11, 6), .pdd (4490000000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((11, 7), .pdd (526000000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((11, 8), .pdd (115000000) { m := 1638, r := 0, t := 1 } 820 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m1_i0_r7_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid1_nineteen_W_G (some B_mid0_nineteen_W_G) caps_19_w19_2 chain_19_G_m1_i0_r7 = true := by
  decide +kernel

def chain_19_G_m1_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 75980724120 / 937,
  Dcell := 15785469,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000],
    B' := 82953 / 100,
    cert := { m := 1659, r := 3 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 23475000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 2000, 3 / 200, 47 / 2000, 29 / 1000, 79 / 2000, 23 / 500, 53 / 1000, 131 / 2000, 131 / 2000],
        ds := [3599 / 100000000, 25297 / 100000000, 61093 / 100000000, 2609 / 3125000, 55659 / 50000000, 5937 / 4000000, 197901 / 100000000, 65967 / 25000000, 14073 / 4000000, 469101 / 100000000],
        B' := 38203 / 50,
        cert := { m := 1528, r := 3 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 12), .pdd (42300) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((4, 13), .pdd (25900) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 10), .pdd (438000) { m := 1659, r := 0, t := 1 } 830 1 4 10),
        ((5, 11), .pdd (211000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((5, 12), .pdd (117000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((5, 13), .pdd (71800) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 9), .pdd (2210000) { m := 1659, r := 0, t := 1 } 830 1 4 10),
        ((6, 10), .pdd (882000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((6, 11), .pdd (426000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((6, 12), .pdd (236000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((6, 13), .pdd (145000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((7, 8), .pdd (17800000) { m := 1659, r := 0, t := 1 } 830 1 4 10),
        ((7, 9), .pdd (5410000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((7, 10), .pdd (2160000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((7, 11), .pdd (1040000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((7, 12), .pdd (577000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((8, 8), .pdd (41400000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((8, 9), .pdd (12600000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((8, 10), .pdd (5030000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((8, 11), .pdd (2430000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((9, 7), .pdd (353000000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((9, 8), .pdd (71400000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((9, 9), .pdd (21700000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((9, 10), .pdd (8680000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((10, 7), .pdd (1130000000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((10, 8), .pdd (228000000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((10, 9), .pdd (69300000) { m := 1659, r := 0, t := 1 } 830 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m1_i0_r8_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid1_nineteen_W_G (some B_mid0_nineteen_W_G) caps_19_w19_2 chain_19_G_m1_i0_r8 = true := by
  decide +kernel

def chain_19_G_m1_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 25495440312400 / 11127,
  Dcell := 353122442,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000],
    B' := 807,
    cert := { m := 1614, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 1735800000000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 23 / 2000, 19 / 1000, 57 / 2000, 9 / 250, 23 / 500, 53 / 1000, 131 / 2000, 143 / 2000],
        ds := [809 / 10000000, 4479 / 10000000, 9149 / 10000000, 13713 / 10000000, 3657 / 2000000, 24381 / 10000000, 8127 / 2500000, 2709 / 625000, 57793 / 10000000],
        B' := 34981 / 50,
        cert := { m := 1399, r := 6 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 13), .pdd (2630) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 11), .pdd (14300) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((4, 12), .pdd (9000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((4, 13), .pdd (6140) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 9), .pdd (129500) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((5, 10), .pdd (62900) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((5, 11), .pdd (35500) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((5, 12), .pdd (22400) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((5, 13), .pdd (15300) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 8), .pdd (705000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((6, 9), .pdd (276000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((6, 10), .pdd (134000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((6, 11), .pdd (75800) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((6, 12), .pdd (47700) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((6, 13), .pdd (32600) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((7, 8), .pdd (1680000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((7, 9), .pdd (659000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((7, 10), .pdd (320000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((7, 11), .pdd (181000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((7, 12), .pdd (114000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((8, 7), .pdd (10800000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((8, 8), .pdd (3060000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((8, 9), .pdd (1200000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((8, 10), .pdd (583000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((8, 11), .pdd (329000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((9, 6), .pdd (153000000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((9, 7), .pdd (25600000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((9, 8), .pdd (7260000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((9, 9), .pdd (2840000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((9, 10), .pdd (1380000) { m := 1614, r := 0, t := 1 } 807 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m1_i0_r9_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid1_nineteen_W_G (some B_mid0_nineteen_W_G) caps_19_w19_2 chain_19_G_m1_i0_r9 = true := by
  decide +kernel

def chain_19_G_m1_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 809307081719800 / 1277,
  Dcell := 11209239359,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000],
    B' := 1605 / 2,
    cert := { m := 1605, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 123950000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 23 / 2000, 47 / 2000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000],
        ds := [1439 / 10000000, 3849 / 10000000, 503 / 400000, 16767 / 10000000, 5589 / 2500000, 29809 / 10000000, 19873 / 5000000, 10599 / 2000000],
        B' := 68747 / 100,
        cert := { m := 1374, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 12), .pdd (4170) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((3, 13), .pdd (2770) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 10), .pdd (31500) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((4, 11), .pdd (17200) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((4, 12), .pdd (10500) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((4, 13), .pdd (6960) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 9), .pdd (164000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((5, 10), .pdd (76600) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((5, 11), .pdd (41800) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((5, 12), .pdd (25500) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((5, 13), .pdd (16900) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 8), .pdd (1010000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((6, 9), .pdd (377000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((6, 10), .pdd (176000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((6, 11), .pdd (95900) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((6, 12), .pdd (58500) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((6, 13), .pdd (38900) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((7, 7), .pdd (8180000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((7, 8), .pdd (2180000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((7, 9), .pdd (814000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((7, 10), .pdd (380000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((7, 11), .pdd (207000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((7, 12), .pdd (126000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((8, 6), .pdd (110000000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((8, 7), .pdd (17100000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((8, 8), .pdd (4550000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((8, 9), .pdd (1700000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((8, 10), .pdd (792000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((8, 11), .pdd (432000) { m := 1605, r := 0, t := 1 } 803 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m1_i0_r10_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid1_nineteen_W_G (some B_mid0_nineteen_W_G) caps_19_w19_2 chain_19_G_m1_i0_r10 = true := by
  decide +kernel

def chain_19_G_m1_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 16821193384902823600 / 1703,
  Dcell := 116490258898219,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000],
    B' := 20818 / 25,
    cert := { m := 1665, r := 11 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 1990000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 23 / 2000, 33 / 2000, 7 / 250, 7 / 200, 43 / 1000, 53 / 1000],
        ds := [639 / 10000000, 549 / 1250000, 183 / 312500, 15339 / 10000000, 5113 / 2500000, 2727 / 1000000, 9599 / 2500000],
        B' := 74599 / 100,
        cert := { m := 1491, r := 49 / 50, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 13), .pdd (22300) { m := 1665, r := 0, t := 1 } 833 1 2 10),
        ((3, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 11), .pdd (161100) { m := 1665, r := 11 / 25, t := 4 } 833 8 35 1000),
        ((4, 12), .pdd (81400) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((4, 13), .pdd (46200) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((4, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1550, r := 0, t := 1 }),
        ((5, 10), .pdd (948000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((5, 11), .pdd (410000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((5, 12), .pdd (207000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((5, 13), .pdd (118000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((5, 14), .dmax { m := 1550, r := 0, t := 1 }),
        ((6, 9), .pdd (6340000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((6, 10), .pdd (2220000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((6, 11), .pdd (960000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((6, 12), .pdd (485000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((6, 13), .pdd (275000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((7, 8), .pdd (50900000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((7, 9), .pdd (13100000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((7, 10), .pdd (4590000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((7, 11), .pdd (1990000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((7, 12), .pdd (1000000) { m := 1665, r := 0, t := 1 } 833 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m1_i0_r11_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid1_nineteen_W_G (some B_mid0_nineteen_W_G) caps_19_w19_2 chain_19_G_m1_i0_r11 = true := by
  decide +kernel

private def Wlo_19_G_m1 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_19_G_m1 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 19 / 2

private def capsOf_19_G_m1 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_19_w19_2

private def chainOf_19_G_m1 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_19_G_m1_i0_r5
  | _, 1 => chain_19_G_m1_i0_r6
  | _, 2 => chain_19_G_m1_i0_r7
  | _, 3 => chain_19_G_m1_i0_r8
  | _, 4 => chain_19_G_m1_i0_r9
  | _, 5 => chain_19_G_m1_i0_r10
  | _, _ => chain_19_G_m1_i0_r11

private def ivList_19_G_m1 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_nineteen_W_G_m1
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 19 GenumCaps.genumCaps19)
    (hprime_divs : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_nineteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 19 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_nineteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_nineteen_W_G primes_nineteen_W_G
    716 0 0 1 modulus_nineteen_W_G primes_nineteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_nineteen_W_G.toFinset, q) = NQ_nineteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_nineteen_W_G_eq.symm)
  have hdvd : 232792560 * NQ_nineteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_19_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 19) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_nineteen_W_G) (Q := primes_nineteen_W_G.toFinset) (facs := facsBase19)
    (tab := GcdShiftGen.dmaxTable 19) (Mn := StagedCells.sharpM_19)
    (B_mid := B_mid1_nineteen_W_G) (B_prior := (some B_mid0_nineteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_19_ok hdvd GcdShiftGen.checkDmaxTable_19_ok sharpM_19_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_nineteen_W_G_m0 hprev hgenum hprime_divs v hv hprim)
    ivList_19_G_m1 Wlo_19_G_m1 Whi_19_G_m1 capsOf_19_G_m1 (fun _ => Fin 7) chainOf_19_G_m1
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_19_G_m1], by norm_num [Wlo_19_G_m1]; linarith, by norm_num [Whi_19_G_m1]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_19 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_19_zero_4 a hra ha_le; omega
      · have hrow : effCapG_19 5 a ≤ 899 := effCapG_19_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_19_G_m1 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m1 iv ⟨0, by omega⟩).Dcell = 899 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 6 a ≤ 54561 := effCapG_19_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_19_G_m1 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m1 iv ⟨1, by omega⟩).Dcell = 54561 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 7 a ≤ 927536 := effCapG_19_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_19_G_m1 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m1 iv ⟨2, by omega⟩).Dcell = 927536 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 8 a ≤ 15785469 := effCapG_19_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_19_G_m1 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m1 iv ⟨3, by omega⟩).Dcell = 15785469 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 9 a ≤ 353122442 := effCapG_19_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_19_G_m1 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m1 iv ⟨4, by omega⟩).Dcell = 353122442 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 10 a ≤ 11209239359 := effCapG_19_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_19_G_m1 iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m1 iv ⟨5, by omega⟩).Dcell = 11209239359 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 11 a ≤ 116490258898219 := effCapG_19_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_19_G_m1 iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m1 iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_19_G_m1 iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_19_G_m1 iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_19_G_m1 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_19_G_m1_i0_r5 from rfl]; dsimp only [chain_19_G_m1_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (55229 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m1 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_19_G_m1_i0_r6 from rfl]; dsimp only [chain_19_G_m1_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (44261 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m1 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_19_G_m1_i0_r7 from rfl]; dsimp only [chain_19_G_m1_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (35347 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m1 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_19_G_m1_i0_r8 from rfl]; dsimp only [chain_19_G_m1_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2811 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m1 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_19_G_m1_i0_r9 from rfl]; dsimp only [chain_19_G_m1_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (11127 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m1 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_19_G_m1_i0_r10 from rfl]; dsimp only [chain_19_G_m1_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (1277 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_19_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m1 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_19_G_m1_i0_r11 from rfl]; dsimp only [chain_19_G_m1_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (1703 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_19_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_19_w19_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_19_G_m1, caps_19_w19_2] using hRle) (by simpa [capsOf_19_G_m1, caps_19_w19_2] using hcap_ne) s hs
      simpa [Whi_19_G_m1] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_19_G_m1_i0_r5_ok
      · exact chain_19_G_m1_i0_r6_ok
      · exact chain_19_G_m1_i0_r7_ok
      · exact chain_19_G_m1_i0_r8_ok
      · exact chain_19_G_m1_i0_r9_ok
      · exact chain_19_G_m1_i0_r10_ok
      · exact chain_19_G_m1_i0_r11_ok

def B_mid2_nineteen_W_G : ℚ := 749

def chain_19_G_m2_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 129815600 / 55229,
  Dcell := 899,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40, 13 / 140],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000, 1198859 / 100000000],
    B' := 17383 / 20,
    cert := { m := 1738, r := 3 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 2987000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 3 / 340, 3 / 200, 47 / 2000, 31 / 1000, 1 / 25, 91 / 2000, 53 / 1000, 131 / 2000, 131 / 2000, 79 / 1000, 13 / 140],
        ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 14713 / 25000000, 2609 / 3125000, 55659 / 50000000, 5937 / 4000000, 197901 / 100000000, 65967 / 25000000, 14073 / 4000000, 469101 / 100000000, 742587 / 100000000, 990117 / 100000000],
        B' := 4244 / 5,
        cert := { m := 1697, r := 3 / 5, t := 4 }
      },
      closures := [
        ((4, 14), .pdd (176) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 12), .pdd (372) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 13), .pdd (371) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 10), .pdd (1010) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 11), .pdd (925) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 12), .pdd (863) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 13), .pdd (861) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 9), .pdd (2390) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 10), .pdd (2110) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 11), .pdd (1920) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 12), .pdd (1790) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 8), .pdd (7270) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 9), .pdd (6060) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 10), .pdd (5330) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 11), .pdd (4860) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 8), .pdd (16000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 9), .pdd (13300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 10), .pdd (11700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 7), .pdd (34300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 8), .pdd (26100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 9), .pdd (21800) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 7), .pdd (111000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 8), .pdd (84700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 6), .pdd (257000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 7), .pdd (167000) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    },
    {
      lamPrev := 350760000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 11 / 1000, 19 / 1000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 8 / 125, 131 / 2000, 161 / 2000, 41 / 500, 13 / 140],
        ds := [2769 / 100000000, 2907 / 25000000, 8499 / 25000000, 33817 / 50000000, 90179 / 100000000, 120239 / 100000000, 160319 / 100000000, 213759 / 100000000, 285013 / 100000000, 190009 / 50000000, 506691 / 100000000, 675589 / 100000000, 450393 / 50000000],
        B' := 83667 / 100,
        cert := { m := 1673, r := 17 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 15), .pdd (177 / 2) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 13), .pdd (216) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .pdd (210) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 11), .pdd (544) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 12), .pdd (481) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 13), .pdd (458) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 10), .pdd (1600) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 11), .pdd (1370) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 12), .pdd (1210) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 13), .pdd (1150) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 9), .pdd (4420) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 10), .pdd (3590) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 11), .pdd (3070) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 12), .pdd (2710) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 8), .pdd (11600) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 9), .pdd (8720) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 10), .pdd (7090) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 11), .pdd (6060) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 7), .pdd (32000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 8), .pdd (21500) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 9), .pdd (16200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 10), .pdd (13200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 6), .pdd (253000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 7), .pdd (139000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 8), .pdd (93300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 6), .pdd (719000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 7), .pdd (394000) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    },
    {
      lamPrev := 97851000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 23 / 2000, 41 / 2000, 57 / 2000, 1 / 25, 49 / 1000, 53 / 1000, 131 / 2000, 9 / 125, 41 / 500, 41 / 500, 199 / 2000],
        ds := [2769 / 100000000, 2907 / 25000000, 1203 / 3125000, 3567 / 5000000, 95121 / 100000000, 31707 / 25000000, 33821 / 20000000, 112737 / 50000000, 300633 / 100000000, 80169 / 20000000, 534461 / 100000000, 142523 / 20000000, 317593 / 25000000],
        B' := 41383 / 50,
        cert := { m := 1655, r := 8 / 25, t := 4 }
      },
      closures := [
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 12), .pdd (291) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 13), .pdd (269) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 9), .pdd (2390) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 10), .pdd (1850) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 11), .pdd (1520) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 12), .pdd (1300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 13), .pdd (1210) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 8), .pdd (7230) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 9), .pdd (5150) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 10), .pdd (3990) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 11), .pdd (3280) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 12), .pdd (2810) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 7), .pdd (54600) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 8), .pdd (33900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 9), .pdd (24100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 10), .pdd (18700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 6), .pdd (252000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 7), .pdd (125000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 8), .pdd (77600) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 9), .pdd (55300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 6), .pdd (479000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 7), .pdd (237000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 8), .pdd (148000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((13, 5), .pdd (5750000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((13, 6), .pdd (1870000) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    },
    {
      lamPrev := 37908000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 27 / 2000, 47 / 2000, 67 / 2000, 43 / 1000, 53 / 1000, 31 / 500, 131 / 2000, 41 / 500, 41 / 500, 9 / 100, 53 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 29247 / 50000000, 21423 / 25000000, 7141 / 6250000, 76171 / 50000000, 203123 / 100000000, 270831 / 100000000, 361109 / 100000000, 481479 / 100000000, 641973 / 100000000, 171193 / 20000000, 627137 / 50000000],
        B' := 40407 / 50,
        cert := { m := 1616, r := 7 / 25, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (124) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 12), .pdd (312) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 13), .pdd (284) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 10), .pdd (1010) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 11), .pdd (803) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 12), .pdd (672) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 13), .pdd (610) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 9), .pdd (2910) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 10), .pdd (2180) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 11), .pdd (1740) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 12), .pdd (1460) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 13), .pdd (1320) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 8), .pdd (8850) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 9), .pdd (6030) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 10), .pdd (4510) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 11), .pdd (3600) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 12), .pdd (3010) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 7), .pdd (31900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 8), .pdd (18800) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 9), .pdd (12800) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 10), .pdd (9580) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 11), .pdd (7650) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 6), .pdd (270000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 7), .pdd (124000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 8), .pdd (73100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 9), .pdd (49800) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 5), .pdd (5700000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 6), .pdd (1670000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 7), .pdd (767000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((13, 5), .pdd (8090000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((13, 6), .pdd (2370000) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    },
    {
      lamPrev := 4854500000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 33 / 2000, 57 / 2000, 37 / 1000, 193 / 4000, 23 / 400, 131 / 2000, 31 / 400, 41 / 500, 97 / 1000, 53 / 500, 53 / 500],
        ds := [2769 / 100000000, 26127 / 100000000, 65631 / 100000000, 87509 / 100000000, 116679 / 100000000, 38893 / 25000000, 20743 / 10000000, 138287 / 50000000, 184383 / 50000000, 491689 / 100000000, 327793 / 50000000, 174823 / 20000000, 1165487 / 100000000],
        B' := 39913 / 50,
        cert := { m := 1596, r := 13 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 13), .pdd (182) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 14), .pdd (163) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 11), .pdd (530) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 12), .pdd (421) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 13), .pdd (366) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 9), .pdd (2410) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 10), .pdd (1670) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 11), .pdd (1260) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 12), .pdd (997) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 13), .pdd (868) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 8), .pdd (7890) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 9), .pdd (4880) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 10), .pdd (3390) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 11), .pdd (2540) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 12), .pdd (2020) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 13), .pdd (1760) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 7), .pdd (32700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 8), .pdd (17000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 9), .pdd (10500) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 10), .pdd (7320) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 11), .pdd (5490) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 12), .pdd (4360) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 7), .pdd (72700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 8), .pdd (37800) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 9), .pdd (23400) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 10), .pdd (16300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 11), .pdd (12200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 6), .pdd (342000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 7), .pdd (134000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 8), .pdd (69600) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 9), .pdd (43100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 10), .pdd (29900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 5), .pdd (5680000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 6), .pdd (1320000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 7), .pdd (518000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 8), .pdd (269000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 5), .pdd (11200000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 6), .pdd (2620000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 7), .pdd (1020000) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    },
    {
      lamPrev := 1715700000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 11 / 125, 51 / 500, 53 / 500, 53 / 500],
        ds := [3599 / 100000000, 25297 / 100000000, 65631 / 100000000, 87509 / 100000000, 116679 / 100000000, 38893 / 25000000, 20743 / 10000000, 138287 / 50000000, 184383 / 50000000, 491689 / 100000000, 327793 / 50000000, 174823 / 20000000, 1165487 / 100000000],
        B' := 79607 / 100,
        cert := { m := 1592, r := 7 / 50, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 13), .pdd (204) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 14), .pdd (180) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 9), .pdd (3120) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 10), .pdd (2090) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 11), .pdd (1520) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 12), .pdd (1170) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 13), .pdd (998) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((8, 6), .pdd (311000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 7), .pdd (112000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 8), .pdd (54700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 9), .pdd (32300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 10), .pdd (21600) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 11), .pdd (15700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 5), .pdd (5640000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 6), .pdd (1170000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 7), .pdd (422000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 8), .pdd (207000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 9), .pdd (122000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 5), .pdd (9350000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 6), .pdd (1940000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 7), .pdd (699000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 8), .pdd (342000) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    },
    {
      lamPrev := 1363400000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 17 / 2000, 19 / 1000, 3 / 100, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 53 / 500, 109 / 1000],
        ds := [4899 / 100000000, 23997 / 100000000, 69423 / 100000000, 18513 / 20000000, 6171 / 5000000, 164561 / 100000000, 43883 / 20000000, 146277 / 50000000, 48759 / 12500000, 520097 / 100000000, 693463 / 100000000, 462309 / 50000000, 49313 / 4000000],
        B' := 39389 / 50,
        cert := { m := 1575, r := 14 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 10), .pdd (1000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 11), .pdd (725) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 12), .pdd (557) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 13), .pdd (472) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((10, 5), .pdd (6260000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 6), .pdd (1270000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 7), .pdd (448000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 8), .pdd (216000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 9), .pdd (126000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((13, 4), .pdd (1010000000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((13, 5), .pdd (65100000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((13, 6), .pdd (13200000) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    },
    {
      lamPrev := 569180000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 19 / 2000, 43 / 2000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 53 / 500, 16 / 125],
        ds := [4899 / 100000000, 7799 / 25000000, 88671 / 100000000, 118229 / 100000000, 157639 / 100000000, 105093 / 50000000, 35031 / 12500000, 74733 / 20000000, 24911 / 5000000, 332147 / 50000000, 442863 / 50000000, 147621 / 12500000, 1029497 / 50000000],
        B' := 18929 / 25,
        cert := { m := 1514, r := 8 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (433 / 5) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((2, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 12), .pdd (286) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 13), .pdd (238) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 14), .pdd (205) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 10), .pdd (1240) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 11), .pdd (872) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 12), .pdd (656) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 13), .pdd (545) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((13, 4), .pdd (1000000000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((13, 5), .pdd (56000000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((13, 6), .pdd (10300000) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    },
    {
      lamPrev := 22688000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000],
        ds := [1439 / 10000000, 3863 / 5000000, 5151 / 5000000, 13737 / 10000000, 18317 / 10000000, 24423 / 10000000, 8141 / 2500000, 43419 / 10000000, 14473 / 2500000, 7719 / 1000000, 102921 / 10000000, 137229 / 10000000, 182973 / 10000000],
        B' := 72517 / 100,
        cert := { m := 1450, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 13), .pdd (211 / 5) { m := 1514, r := 0, t := 1 } 758 1 8 10),
        ((2, 14), .pdd (383 / 10) { m := 1514, r := 0, t := 1 } 758 0 0 1),
        ((2, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 11), .pdd (160) { m := 1514, r := 0, t := 1 } 758 0 0 1),
        ((3, 12), .pdd (129) { m := 1514, r := 0, t := 1 } 758 0 0 1),
        ((3, 13), .pdd (114) { m := 1514, r := 0, t := 1 } 758 0 0 1),
        ((3, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((12, 4), .pdd (36100000) { m := 1514, r := 0, t := 1 } 758 0 0 1),
        ((12, 5), .pdd (4230000) { m := 1514, r := 0, t := 1 } 758 0 0 1),
        ((12, 6), .pdd (1200000) { m := 1514, r := 0, t := 1 } 758 0 0 1),
        ((12, 7), .pdd (523000) { m := 1514, r := 0, t := 1 } 758 0 0 1),
        ((13, 4), .pdd (53500000) { m := 1514, r := 0, t := 1 } 758 0 0 1),
        ((13, 5), .pdd (6280000) { m := 1514, r := 0, t := 1 } 758 0 0 1),
        ((13, 6), .pdd (1780000) { m := 1514, r := 0, t := 1 } 758 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m2_i0_r5_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid2_nineteen_W_G (some B_mid1_nineteen_W_G) caps_19_w19_2 chain_19_G_m2_i0_r5 = true := by
  decide +kernel

def chain_19_G_m2_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 7878608400 / 44261,
  Dcell := 54561,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000],
    B' := 86823 / 100,
    cert := { m := 1736, r := 23 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 2173300000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 3 / 340, 31 / 2000, 47 / 2000, 61 / 2000, 79 / 2000, 9 / 200, 53 / 1000, 131 / 2000, 131 / 2000, 39 / 500],
        ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 62477 / 100000000, 83303 / 100000000, 111071 / 100000000, 29619 / 20000000, 9873 / 5000000, 3291 / 1250000, 351041 / 100000000, 93611 / 20000000, 179357 / 25000000],
        B' := 84597 / 100,
        cert := { m := 1691, r := 47 / 50, t := 6 }
      },
      closures := [
        ((4, 13), .pdd (179) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .pdd (179) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 12), .pdd (400) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 13), .pdd (399) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 10), .pdd (1020) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 11), .pdd (971) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 12), .pdd (959) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 13), .pdd (957) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 9), .pdd (2390) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 10), .pdd (2110) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 11), .pdd (2010) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 12), .pdd (1980) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 8), .pdd (7230) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 9), .pdd (6050) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 10), .pdd (5340) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 11), .pdd (5090) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 8), .pdd (15400) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 9), .pdd (12900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 10), .pdd (11400) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 7), .pdd (32900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 8), .pdd (25200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 9), .pdd (21100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 7), .pdd (107000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 8), .pdd (81600) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 6), .pdd (258000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 7), .pdd (169000) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    },
    {
      lamPrev := 208740000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 23 / 2000, 19 / 1000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 13 / 200, 131 / 2000, 41 / 500, 41 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 1203 / 3125000, 3567 / 5000000, 95121 / 100000000, 31707 / 25000000, 33821 / 20000000, 112737 / 50000000, 300633 / 100000000, 80169 / 20000000, 534461 / 100000000, 142523 / 20000000],
        B' := 8273 / 10,
        cert := { m := 1654, r := 3 / 5, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 15), .pdd (94) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 13), .pdd (245) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 11), .pdd (587) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 12), .pdd (546) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 13), .pdd (519) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 10), .pdd (1660) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 11), .pdd (1480) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 12), .pdd (1380) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 13), .pdd (1310) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 9), .pdd (4610) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 10), .pdd (3730) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 11), .pdd (3310) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 12), .pdd (3080) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 8), .pdd (12100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 9), .pdd (9090) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 10), .pdd (7360) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 11), .pdd (6530) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 7), .pdd (32200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 8), .pdd (21400) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 9), .pdd (16100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 10), .pdd (13000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 6), .pdd (251300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 7), .pdd (137000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 8), .pdd (91000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 6), .pdd (765000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 7), .pdd (416000) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    },
    {
      lamPrev := 29227000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 29 / 2000, 47 / 2000, 13 / 400, 43 / 1000, 53 / 1000, 121 / 2000, 131 / 2000, 163 / 2000, 41 / 500, 11 / 125],
        ds := [2769 / 100000000, 2907 / 25000000, 61321 / 100000000, 40881 / 50000000, 109017 / 100000000, 36339 / 25000000, 193809 / 100000000, 258413 / 100000000, 344551 / 100000000, 229701 / 50000000, 76567 / 12500000, 163343 / 20000000],
        B' := 81121 / 100,
        cert := { m := 1622, r := 21 / 50, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (121) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 12), .pdd (330) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 13), .pdd (300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 10), .pdd (1010) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 11), .pdd (845) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 12), .pdd (749) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 13), .pdd (681) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 9), .pdd (2760) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 10), .pdd (2080) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 11), .pdd (1740) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 12), .pdd (1540) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 13), .pdd (1400) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 8), .pdd (8330) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 9), .pdd (5710) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 10), .pdd (4300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 11), .pdd (3590) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 12), .pdd (3190) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 7), .pdd (31900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 8), .pdd (18900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 9), .pdd (13000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 10), .pdd (9770) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 11), .pdd (8170) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 7), .pdd (79900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 8), .pdd (47400) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 9), .pdd (32500) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 10), .pdd (24500) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 6), .pdd (255000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 7), .pdd (118000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 8), .pdd (70200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 9), .pdd (48200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 5), .pdd (5680000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 6), .pdd (1690000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 7), .pdd (787000) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    },
    {
      lamPrev := 5378200000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 2 / 125, 27 / 1000, 7 / 200, 91 / 2000, 53 / 1000, 131 / 2000, 31 / 400, 41 / 500, 89 / 1000, 53 / 500],
        ds := [2769 / 100000000, 26127 / 100000000, 18373 / 25000000, 22737 / 20000000, 151581 / 100000000, 50527 / 25000000, 134739 / 50000000, 71861 / 20000000, 239537 / 50000000, 319383 / 50000000, 106461 / 12500000, 1325867 / 100000000],
        B' := 15443 / 20,
        cert := { m := 1544, r := 3 / 10, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 13), .pdd (181) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 14), .pdd (163) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 11), .pdd (511) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 12), .pdd (434) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 13), .pdd (381) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 10), .pdd (1560) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 11), .pdd (1240) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 12), .pdd (1050) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 13), .pdd (923) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 8), .pdd (7220) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 9), .pdd (4580) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 10), .pdd (3240) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 11), .pdd (2570) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 12), .pdd (2180) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 13), .pdd (1920) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 7), .pdd (57100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 8), .pdd (30600) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 9), .pdd (19400) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 10), .pdd (13700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 11), .pdd (10900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 6), .pdd (258000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 7), .pdd (105000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 8), .pdd (56300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 9), .pdd (35700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 10), .pdd (25300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 6), .pdd (637000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 7), .pdd (259000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 8), .pdd (139000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 9), .pdd (88100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 5), .pdd (5640000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 6), .pdd (1390000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 7), .pdd (567000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 8), .pdd (304000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 5), .pdd (8010000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 6), .pdd (1980000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((12, 7), .pdd (805000) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    },
    {
      lamPrev := 88062000000000000000000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 13 / 1000, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000],
        ds := [1209 / 10000000, 5549 / 10000000, 5331 / 5000000, 14217 / 10000000, 4739 / 2500000, 1011 / 400000, 337 / 100000, 22467 / 5000000, 59913 / 10000000, 19971 / 2500000, 6657 / 625000, 2219 / 156250],
        B' := 72981 / 100,
        cert := { m := 1459, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 14), .pdd (979 / 10) { m := 1544, r := 0, t := 1 } 773 1 8 10),
        ((2, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 11), .pdd (417) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((3, 12), .pdd (327) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((3, 13), .pdd (269) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((3, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 10), .pdd (1480) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((4, 11), .pdd (1070) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((4, 12), .pdd (841) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((4, 13), .pdd (690) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 9), .pdd (5720) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((5, 10), .pdd (3610) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((5, 11), .pdd (2600) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((5, 12), .pdd (2040) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((5, 13), .pdd (1680) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 8), .pdd (23900) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((6, 9), .pdd (13100) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((6, 10), .pdd (8280) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((6, 11), .pdd (5980) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((6, 12), .pdd (4690) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((6, 13), .pdd (3850) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((7, 7), .pdd (115000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((7, 8), .pdd (51600) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((7, 9), .pdd (28400) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((7, 10), .pdd (17900) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((7, 11), .pdd (12900) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((7, 12), .pdd (10100) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((8, 6), .pdd (752000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((8, 7), .pdd (241000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((8, 8), .pdd (108000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((8, 9), .pdd (59100) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((8, 10), .pdd (37300) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((8, 11), .pdd (26900) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((10, 5), .pdd (15200000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((10, 6), .pdd (2700000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((10, 7), .pdd (865000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((10, 8), .pdd (387000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((10, 9), .pdd (212000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((11, 5), .pdd (26500000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((11, 6), .pdd (4700000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((11, 7), .pdd (1510000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((11, 8), .pdd (673000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((12, 4), .pdd (796000000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((12, 5), .pdd (42800000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((12, 6), .pdd (7590000) { m := 1544, r := 0, t := 1 } 773 0 0 1),
        ((12, 7), .pdd (2430000) { m := 1544, r := 0, t := 1 } 773 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m2_i0_r6_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid2_nineteen_W_G (some B_mid1_nineteen_W_G) caps_19_w19_2 chain_19_G_m2_i0_r6 = true := by
  decide +kernel

def chain_19_G_m2_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 133936198400 / 35347,
  Dcell := 927536,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000],
    B' := 21272 / 25,
    cert := { m := 1701, r := 19 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 279350000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 23 / 2000, 19 / 1000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 117 / 2000, 131 / 2000, 37 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 1203 / 3125000, 79257 / 100000000, 26419 / 25000000, 70451 / 50000000, 18787 / 10000000, 125247 / 50000000, 41749 / 12500000, 445323 / 100000000, 118753 / 20000000],
        B' := 40069 / 50,
        cert := { m := 1602, r := 19 / 25, t := 6 }
      },
      closures := [
        ((2, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 15), .pdd (175 / 2) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 13), .pdd (225) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .pdd (218) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 11), .pdd (531) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 12), .pdd (499) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 13), .pdd (477) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 10), .pdd (1460) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 11), .pdd (1340) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 12), .pdd (1260) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 13), .pdd (1200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 9), .pdd (3700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 10), .pdd (3270) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 11), .pdd (3000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 12), .pdd (2820) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 8), .pdd (9060) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 9), .pdd (7300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 10), .pdd (6450) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 11), .pdd (5910) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 7), .pdd (32200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 8), .pdd (22300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 9), .pdd (18000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 10), .pdd (15900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 7), .pdd (71800) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 8), .pdd (49900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 9), .pdd (40200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 6), .pdd (253000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 7), .pdd (146000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 8), .pdd (101000) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    },
    {
      lamPrev := 1525800000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 131 / 2000, 31 / 400, 41 / 500, 51 / 500],
        ds := [3599 / 100000000, 25297 / 100000000, 49329 / 50000000, 16443 / 12500000, 5481 / 3125000, 1827 / 781250, 1218 / 390625, 1624 / 390625, 277163 / 50000000, 369551 / 50000000, 367963 / 25000000],
        B' := 2961 / 4,
        cert := { m := 1480, r := 1 / 2, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 13), .pdd (207) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 14), .pdd (182) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 11), .pdd (686) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 12), .pdd (565) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 13), .pdd (483) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 9), .pdd (2510) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 10), .pdd (1830) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 11), .pdd (1430) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 12), .pdd (1180) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 13), .pdd (1010) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 8), .pdd (9100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 9), .pdd (5760) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 10), .pdd (4200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 11), .pdd (3290) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 12), .pdd (2710) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 13), .pdd (2320) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 7), .pdd (38600) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 8), .pdd (19700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 9), .pdd (12400) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 10), .pdd (9080) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 11), .pdd (7110) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 12), .pdd (5850) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 7), .pdd (85700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 8), .pdd (43700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 9), .pdd (27700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 10), .pdd (20200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 11), .pdd (15800) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 6), .pdd (414000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 7), .pdd (158000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 8), .pdd (80300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 9), .pdd (50900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 10), .pdd (37100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 6), .pdd (1020000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 7), .pdd (389000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 8), .pdd (198000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 9), .pdd (125000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 5), .pdd (5890000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 6), .pdd (1320000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 7), .pdd (503000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((11, 8), .pdd (256000) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m2_i0_r7_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid2_nineteen_W_G (some B_mid1_nineteen_W_G) caps_19_w19_2 chain_19_G_m2_i0_r7 = true := by
  decide +kernel

def chain_19_G_m2_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 75980724120 / 937,
  Dcell := 15785469,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000],
    B' := 82953 / 100,
    cert := { m := 1659, r := 3 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 23475000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 3 / 200, 47 / 2000, 33 / 1000, 43 / 1000, 53 / 1000, 111 / 2000, 131 / 2000, 37 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 9449 / 12500000, 107841 / 100000000, 35947 / 25000000, 95859 / 50000000, 409 / 160000, 170417 / 50000000, 227223 / 50000000, 605929 / 100000000],
        B' := 75489 / 100,
        cert := { m := 1509, r := 39 / 50, t := 6 }
      },
      closures := [
        ((2, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 14), .pdd (121) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 12), .pdd (344) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 13), .pdd (312) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 10), .pdd (1010) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 11), .pdd (859) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 12), .pdd (759) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 13), .pdd (689) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 9), .pdd (2640) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 10), .pdd (2130) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 11), .pdd (1810) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 12), .pdd (1600) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 13), .pdd (1450) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 8), .pdd (7310) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 9), .pdd (5460) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 10), .pdd (4410) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 11), .pdd (3760) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 12), .pdd (3320) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 7), .pdd (32000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 8), .pdd (21200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 9), .pdd (15800) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 10), .pdd (12800) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 11), .pdd (10900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 7), .pdd (62900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 8), .pdd (41600) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 9), .pdd (31100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 10), .pdd (25100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 6), .pdd (257000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 7), .pdd (131000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 8), .pdd (86400) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((10, 9), .pdd (64600) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    },
    {
      lamPrev := 9093600000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000],
        ds := [1439 / 10000000, 8581 / 10000000, 5721 / 5000000, 1907 / 1250000, 10171 / 5000000, 27123 / 10000000, 9041 / 2500000, 48219 / 10000000, 64293 / 10000000, 21431 / 2500000],
        B' := 17331 / 25,
        cert := { m := 1386, r := 12 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 13), .pdd (431 / 10) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((2, 14), .pdd (391 / 10) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((2, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 11), .pdd (152) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((3, 12), .pdd (131) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((3, 13), .pdd (116) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((3, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 10), .pdd (473) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((4, 11), .pdd (391) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((4, 12), .pdd (337) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((4, 13), .pdd (298) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 9), .pdd (1470) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((5, 10), .pdd (1150) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((5, 11), .pdd (951) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((5, 12), .pdd (819) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((5, 13), .pdd (726) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 8), .pdd (4650) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((6, 9), .pdd (3370) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((6, 10), .pdd (2640) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((6, 11), .pdd (2180) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((6, 12), .pdd (1880) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((6, 13), .pdd (1670) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((7, 7), .pdd (15700) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((7, 8), .pdd (10000) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((7, 9), .pdd (7270) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((7, 10), .pdd (5700) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((7, 11), .pdd (4720) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((7, 12), .pdd (4060) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((8, 6), .pdd (65400) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((8, 7), .pdd (32700) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((8, 8), .pdd (21000) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((8, 9), .pdd (15200) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((8, 10), .pdd (11900) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((8, 11), .pdd (9840) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((9, 6), .pdd (128000) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((9, 7), .pdd (64000) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((9, 8), .pdd (41100) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((9, 9), .pdd (29700) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((9, 10), .pdd (23300) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((10, 5), .pdd (726000) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((10, 6), .pdd (235000) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((10, 7), .pdd (117000) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((10, 8), .pdd (75300) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((10, 9), .pdd (54500) { m := 1509, r := 0, t := 1 } 755 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m2_i0_r8_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid2_nineteen_W_G (some B_mid1_nineteen_W_G) caps_19_w19_2 chain_19_G_m2_i0_r8 = true := by
  decide +kernel

def chain_19_G_m2_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 25495440312400 / 11127,
  Dcell := 353122442,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000],
    B' := 807,
    cert := { m := 1614, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 1735800000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 39 / 1000, 193 / 4000, 113 / 2000, 131 / 2000, 31 / 400],
        ds := [2769 / 100000000, 26127 / 100000000, 3609 / 3125000, 20369 / 12500000, 21727 / 10000000, 144847 / 50000000, 386259 / 100000000, 128753 / 25000000, 686683 / 100000000],
        B' := 17572 / 25,
        cert := { m := 1405, r := 19 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 13), .pdd (196) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 14), .pdd (173) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 11), .pdd (645) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 12), .pdd (534) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 13), .pdd (459) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 9), .pdd (2410) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 10), .pdd (1770) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 11), .pdd (1390) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 12), .pdd (1150) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 13), .pdd (992) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 8), .pdd (8060) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 9), .pdd (5350) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 10), .pdd (3930) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 11), .pdd (3100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 12), .pdd (2560) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 13), .pdd (2200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 7), .pdd (32000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 8), .pdd (18200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 9), .pdd (12100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 10), .pdd (8860) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 11), .pdd (6980) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 12), .pdd (5780) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 7), .pdd (68200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 8), .pdd (38700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 9), .pdd (25700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 10), .pdd (18900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 11), .pdd (14900) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 6), .pdd (287000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 7), .pdd (125000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 8), .pdd (71100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 9), .pdd (47200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((9, 10), .pdd (34700) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m2_i0_r9_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid2_nineteen_W_G (some B_mid1_nineteen_W_G) caps_19_w19_2 chain_19_G_m2_i0_r9 = true := by
  decide +kernel

def chain_19_G_m2_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 809307081719800 / 1277,
  Dcell := 11209239359,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000],
    B' := 1605 / 2,
    cert := { m := 1605, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 123950000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 23 / 2000, 47 / 2000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000],
        ds := [639 / 10000000, 4649 / 10000000, 503 / 400000, 16767 / 10000000, 5589 / 2500000, 29809 / 10000000, 19873 / 5000000, 10599 / 2000000],
        B' := 69339 / 100,
        cert := { m := 1386, r := 39 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 12), .pdd (376) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 13), .pdd (305) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 10), .pdd (1670) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 11), .pdd (1220) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 12), .pdd (945) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 13), .pdd (767) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 9), .pdd (6100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 10), .pdd (4070) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 11), .pdd (2960) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 12), .pdd (2300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 13), .pdd (1870) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 8), .pdd (23800) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 9), .pdd (14000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 10), .pdd (9340) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 11), .pdd (6800) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 12), .pdd (5270) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 13), .pdd (4280) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 7), .pdd (106000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 8), .pdd (51300) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 9), .pdd (30200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 10), .pdd (20200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 11), .pdd (14700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 12), .pdd (11400) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 6), .pdd (619000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 7), .pdd (220000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 8), .pdd (107000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 9), .pdd (63000) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 10), .pdd (42100) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((8, 11), .pdd (30600) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m2_i0_r10_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid2_nineteen_W_G (some B_mid1_nineteen_W_G) caps_19_w19_2 chain_19_G_m2_i0_r10 = true := by
  decide +kernel

def chain_19_G_m2_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 16821193384902823600 / 1703,
  Dcell := 116490258898219,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000],
    B' := 20818 / 25,
    cert := { m := 1665, r := 11 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 1990000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 3 / 80, 193 / 4000, 109 / 2000],
        ds := [2769 / 100000000, 26127 / 100000000, 3609 / 3125000, 16101 / 10000000, 214681 / 100000000, 143121 / 50000000, 381657 / 100000000],
        B' := 75109 / 100,
        cert := { m := 1502, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 13), .pdd (186) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 14), .pdd (165) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 11), .pdd (606) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 12), .pdd (504) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 13), .pdd (435) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 9), .pdd (2390) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 10), .pdd (1770) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 11), .pdd (1400) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 12), .pdd (1170) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 13), .pdd (1010) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((6, 8), .pdd (7390) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 9), .pdd (4950) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 10), .pdd (3670) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 11), .pdd (2910) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 12), .pdd (2420) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((6, 13), .pdd (2090) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 7), .pdd (31700) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 8), .pdd (18200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 9), .pdd (12200) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 10), .pdd (9030) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 11), .pdd (7160) { m := 1550, r := 0, t := 1 } 775 0 0 1),
        ((7, 12), .pdd (5960) { m := 1550, r := 0, t := 1 } 775 0 0 1)
      ]
    },
    {
      lamPrev := 369230000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400],
        ds := [2559 / 10000000, 7679 / 10000000, 12651 / 10000000, 16869 / 10000000, 22493 / 10000000, 29991 / 10000000, 39989 / 10000000],
        B' := 71709 / 100,
        cert := { m := 1434, r := 9 / 50, t := 2 }
      },
      closures := [
        ((1, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 13), .pdd (336 / 5) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((2, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 11), .pdd (261) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((3, 12), .pdd (214) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((3, 13), .pdd (181) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((3, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 10), .pdd (859) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((4, 11), .pdd (670) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((4, 12), .pdd (548) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((4, 13), .pdd (465) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((4, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1498, r := 0, t := 1 }),
        ((5, 9), .pdd (2860) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((5, 10), .pdd (2090) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((5, 11), .pdd (1630) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((5, 12), .pdd (1330) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((5, 13), .pdd (1130) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((5, 14), .dmax { m := 1498, r := 0, t := 1 }),
        ((7, 7), .pdd (36800) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((7, 8), .pdd (21300) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((7, 9), .pdd (14200) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((7, 10), .pdd (10300) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((7, 11), .pdd (8080) { m := 1502, r := 0, t := 1 } 752 0 0 1),
        ((7, 12), .pdd (6610) { m := 1502, r := 0, t := 1 } 752 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m2_i0_r11_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid2_nineteen_W_G (some B_mid1_nineteen_W_G) caps_19_w19_2 chain_19_G_m2_i0_r11 = true := by
  decide +kernel

private def Wlo_19_G_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_19_G_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 19 / 2

private def capsOf_19_G_m2 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_19_w19_2

private def chainOf_19_G_m2 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_19_G_m2_i0_r5
  | _, 1 => chain_19_G_m2_i0_r6
  | _, 2 => chain_19_G_m2_i0_r7
  | _, 3 => chain_19_G_m2_i0_r8
  | _, 4 => chain_19_G_m2_i0_r9
  | _, 5 => chain_19_G_m2_i0_r10
  | _, _ => chain_19_G_m2_i0_r11

private def ivList_19_G_m2 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_nineteen_W_G_m2
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 19 GenumCaps.genumCaps19)
    (hprime_divs : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_nineteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 19 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_nineteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_nineteen_W_G primes_nineteen_W_G
    716 0 0 1 modulus_nineteen_W_G primes_nineteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_nineteen_W_G.toFinset, q) = NQ_nineteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_nineteen_W_G_eq.symm)
  have hdvd : 232792560 * NQ_nineteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_19_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 19) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_nineteen_W_G) (Q := primes_nineteen_W_G.toFinset) (facs := facsBase19)
    (tab := GcdShiftGen.dmaxTable 19) (Mn := StagedCells.sharpM_19)
    (B_mid := B_mid2_nineteen_W_G) (B_prior := (some B_mid1_nineteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_19_ok hdvd GcdShiftGen.checkDmaxTable_19_ok sharpM_19_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_nineteen_W_G_m1 hprev hgenum hprime_divs v hv hprim)
    ivList_19_G_m2 Wlo_19_G_m2 Whi_19_G_m2 capsOf_19_G_m2 (fun _ => Fin 7) chainOf_19_G_m2
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_19_G_m2], by norm_num [Wlo_19_G_m2]; linarith, by norm_num [Whi_19_G_m2]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_19 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_19_zero_4 a hra ha_le; omega
      · have hrow : effCapG_19 5 a ≤ 899 := effCapG_19_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_19_G_m2 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m2 iv ⟨0, by omega⟩).Dcell = 899 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 6 a ≤ 54561 := effCapG_19_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_19_G_m2 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m2 iv ⟨1, by omega⟩).Dcell = 54561 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 7 a ≤ 927536 := effCapG_19_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_19_G_m2 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m2 iv ⟨2, by omega⟩).Dcell = 927536 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 8 a ≤ 15785469 := effCapG_19_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_19_G_m2 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m2 iv ⟨3, by omega⟩).Dcell = 15785469 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 9 a ≤ 353122442 := effCapG_19_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_19_G_m2 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m2 iv ⟨4, by omega⟩).Dcell = 353122442 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 10 a ≤ 11209239359 := effCapG_19_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_19_G_m2 iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m2 iv ⟨5, by omega⟩).Dcell = 11209239359 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 11 a ≤ 116490258898219 := effCapG_19_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_19_G_m2 iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m2 iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_19_G_m2 iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_19_G_m2 iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_19_G_m2 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_19_G_m2_i0_r5 from rfl]; dsimp only [chain_19_G_m2_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (55229 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m2 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_19_G_m2_i0_r6 from rfl]; dsimp only [chain_19_G_m2_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (44261 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m2 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_19_G_m2_i0_r7 from rfl]; dsimp only [chain_19_G_m2_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (35347 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m2 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_19_G_m2_i0_r8 from rfl]; dsimp only [chain_19_G_m2_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2811 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m2 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_19_G_m2_i0_r9 from rfl]; dsimp only [chain_19_G_m2_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (11127 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m2 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_19_G_m2_i0_r10 from rfl]; dsimp only [chain_19_G_m2_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (1277 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_19_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m2 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_19_G_m2_i0_r11 from rfl]; dsimp only [chain_19_G_m2_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (1703 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_19_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_19_w19_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_19_G_m2, caps_19_w19_2] using hRle) (by simpa [capsOf_19_G_m2, caps_19_w19_2] using hcap_ne) s hs
      simpa [Whi_19_G_m2] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_19_G_m2_i0_r5_ok
      · exact chain_19_G_m2_i0_r6_ok
      · exact chain_19_G_m2_i0_r7_ok
      · exact chain_19_G_m2_i0_r8_ok
      · exact chain_19_G_m2_i0_r9_ok
      · exact chain_19_G_m2_i0_r10_ok
      · exact chain_19_G_m2_i0_r11_ok

def B_mid3_nineteen_W_G : ℚ := 721

def chain_19_G_m3_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 129815600 / 55229,
  Dcell := 899,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40, 13 / 140],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000, 1198859 / 100000000],
    B' := 17383 / 20,
    cert := { m := 1738, r := 3 / 10, t := 4 }
  },
  steps := [
    {
      lamPrev := 2987000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 3 / 340, 3 / 200, 47 / 2000, 13 / 400, 21 / 500, 6 / 125, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500, 13 / 140],
        ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 14713 / 25000000, 2609 / 3125000, 55659 / 50000000, 5937 / 4000000, 197901 / 100000000, 65967 / 25000000, 14073 / 4000000, 469101 / 100000000, 742587 / 100000000, 990117 / 100000000],
        B' := 4244 / 5,
        cert := { m := 1697, r := 3 / 5, t := 4 }
      },
      closures := [
        ((4, 14), .pdd (25) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 15), .pdd (29) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 12), .pdd (75 / 2) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 13), .pdd (451 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 14), .pdd (267 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 10), .pdd (283 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 11), .pdd (338 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 12), .pdd (394 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 13), .pdd (473 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 9), .pdd (467 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 10), .pdd (115) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 11), .pdd (137) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 12), .pdd (160) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 8), .pdd (180) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 9), .pdd (230) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 10), .pdd (283) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 11), .pdd (338) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 8), .pdd (458) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 9), .pdd (585) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 10), .pdd (721) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 7), .pdd (559) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 8), .pdd (749) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 9), .pdd (957) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 7), .pdd (1810) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 8), .pdd (2430) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 6), .pdd (1640) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 7), .pdd (2320) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 350760000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 23 / 2000, 19 / 1000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500, 41 / 500, 13 / 140],
        ds := [2769 / 100000000, 4787 / 50000000, 811 / 2000000, 13509 / 20000000, 4503 / 5000000, 1501 / 1250000, 160107 / 100000000, 213477 / 100000000, 71159 / 25000000, 75903 / 20000000, 506021 / 100000000, 134939 / 20000000, 449797 / 50000000],
        B' := 83697 / 100,
        cert := { m := 1673, r := 47 / 50, t := 6 }
      },
      closures := [
        ((3, 15), .pdd (69 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 16), .pdd (153 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (263 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .pdd (299 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((5, 11), .pdd (439 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 12), .pdd (97 / 2) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 13), .pdd (557 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 14), .pdd (633 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 10), .pdd (987 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 11), .pdd (110) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 12), .pdd (122) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 13), .pdd (140) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 9), .pdd (195) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 10), .pdd (221) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 11), .pdd (248) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 12), .pdd (274) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 8), .pdd (331) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 9), .pdd (384) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 10), .pdd (437) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 11), .pdd (489) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 7), .pdd (485) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 8), .pdd (572) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 9), .pdd (663) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 10), .pdd (754) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 6), .pdd (1760) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 7), .pdd (2110) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 8), .pdd (2490) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 100970000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 23 / 2000, 43 / 2000, 59 / 2000, 21 / 500, 13 / 250, 113 / 2000, 131 / 2000, 39 / 500, 41 / 500, 43 / 500, 53 / 500],
        ds := [2769 / 100000000, 4787 / 50000000, 811 / 2000000, 78613 / 100000000, 52409 / 50000000, 69879 / 50000000, 37269 / 20000000, 248461 / 100000000, 165641 / 50000000, 44171 / 10000000, 588947 / 100000000, 785263 / 100000000, 767923 / 50000000],
        B' := 81891 / 100,
        cert := { m := 1637, r := 41 / 50, t := 6 }
      },
      closures := [
        ((4, 12), .pdd (136 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (152 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .pdd (169 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((5, 10), .pdd (279 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 11), .pdd (301 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 12), .pdd (129 / 2) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 13), .pdd (721 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((6, 9), .pdd (937 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 10), .pdd (102) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 11), .pdd (110) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 12), .pdd (117) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 13), .pdd (131) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 8), .pdd (177) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 9), .pdd (193) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 10), .pdd (210) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 11), .pdd (227) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 12), .pdd (243) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 7), .pdd (424) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 8), .pdd (465) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 9), .pdd (508) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 10), .pdd (552) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 11), .pdd (595) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 6), .pdd (1400) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 7), .pdd (1510) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 8), .pdd (1660) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 9), .pdd (1820) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 5), .pdd (8520) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 6), .pdd (8770) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 7), .pdd (9510) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((13, 5), .pdd (10000) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((13, 6), .pdd (10300) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 15091000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 3 / 200, 49 / 2000, 7 / 200, 87 / 2000, 53 / 1000, 131 / 2000, 77 / 1000, 41 / 500, 179 / 2000, 53 / 500, 53 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 16461 / 25000000, 87793 / 100000000, 58529 / 50000000, 78039 / 50000000, 26013 / 12500000, 277473 / 100000000, 92491 / 25000000, 246643 / 50000000, 131543 / 20000000, 438477 / 50000000, 146159 / 12500000],
        B' := 80561 / 100,
        cert := { m := 1611, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 14), .pdd (98 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 15), .pdd (209 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 11), .pdd (75 / 2) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 12), .pdd (383 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (411 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .pdd (221 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((5, 10), .pdd (779 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 11), .pdd (793 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 12), .pdd (809 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 13), .pdd (869 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((6, 8), .pdd (17543 / 100) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 9), .pdd (176) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 10), .pdd (178) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 11), .pdd (181) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 12), .pdd (185) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 13), .pdd (198) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 8), .pdd (372) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 9), .pdd (373) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 10), .pdd (377) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 11), .pdd (384) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 12), .pdd (392) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 7), .pdd (691) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 8), .pdd (677) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 9), .pdd (678) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 10), .pdd (687) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 11), .pdd (699) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 6), .pdd (1390) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 7), .pdd (1300) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 8), .pdd (1270) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 9), .pdd (1270) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 10), .pdd (1290) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 6), .pdd (3360) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 7), .pdd (3140) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 8), .pdd (3070) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 9), .pdd (3080) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 5), .pdd (8630) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 6), .pdd (7200) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 7), .pdd (6710) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 8), .pdd (6570) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 5), .pdd (12500) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 6), .pdd (10400) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 7), .pdd (9740) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 3719900000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 400, 37 / 2000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 173 / 2000, 51 / 500, 53 / 500, 107 / 1000],
        ds := [2769 / 100000000, 19727 / 100000000, 33489 / 50000000, 11163 / 12500000, 119073 / 100000000, 39691 / 25000000, 105843 / 50000000, 35281 / 12500000, 376331 / 100000000, 20071 / 4000000, 334517 / 50000000, 446023 / 50000000, 237879 / 20000000],
        B' := 3994 / 5,
        cert := { m := 1597, r := 3 / 5, t := 6 }
      },
      closures := [
        ((2, 16), .pdd (23 / 2) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((2, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 13), .pdd (209 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 14), .pdd (219 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 15), .pdd (229 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 11), .pdd (232 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 12), .pdd (457 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (238 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .pdd (249 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((5, 9), .pdd (103) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 10), .pdd (993 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 11), .pdd (969 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 12), .pdd (191 / 2) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 13), .pdd (199 / 2) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((6, 8), .pdd (253) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 9), .pdd (237) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 10), .pdd (228) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 11), .pdd (223) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 12), .pdd (219) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 13), .pdd (228) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 7), .pdd (605) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 8), .pdd (545) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 9), .pdd (512) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 10), .pdd (492) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 11), .pdd (480) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 12), .pdd (473) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 6), .pdd (1510) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 7), .pdd (1260) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 8), .pdd (1140) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 9), .pdd (1070) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 10), .pdd (1030) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 11), .pdd (1000) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 6), .pdd (2960) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 7), .pdd (2470) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 8), .pdd (2230) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 9), .pdd (2090) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 10), .pdd (2010) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 5), .pdd (8490) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 6), .pdd (6060) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 7), .pdd (5060) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 8), .pdd (4560) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 9), .pdd (4280) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 5), .pdd (13200) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 6), .pdd (9450) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 7), .pdd (7890) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 8), .pdd (7110) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((13, 4), .pdd (175000) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((13, 5), .pdd (86100) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((13, 6), .pdd (61400) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 1817400000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 3 / 100, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 53 / 500, 61 / 500],
        ds := [2769 / 100000000, 26127 / 100000000, 43539 / 50000000, 23221 / 20000000, 154807 / 100000000, 20641 / 10000000, 137607 / 50000000, 45869 / 12500000, 48927 / 10000000, 16309 / 2500000, 434907 / 50000000, 144969 / 12500000, 48323 / 3125000],
        B' := 76871 / 100,
        cert := { m := 1537, r := 21 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (61 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((2, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 13), .pdd (49 / 2) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 14), .pdd (253 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 15), .pdd (261 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 10), .pdd (561 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 11), .pdd (268 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 12), .pdd (519 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (266 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .pdd (55) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((10, 5), .pdd (12200) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 6), .pdd (8080) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 7), .pdd (6370) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 8), .pdd (5500) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 9), .pdd (5000) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((13, 4), .pdd (175000) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((13, 5), .pdd (76300) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((13, 6), .pdd (50300) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 76499000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 3 / 200, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000],
        ds := [3599 / 100000000, 15479 / 20000000, 51597 / 50000000, 137593 / 100000000, 91729 / 50000000, 244611 / 100000000, 326149 / 100000000, 217433 / 50000000, 289911 / 50000000, 96637 / 12500000, 206159 / 20000000, 687197 / 50000000, 916263 / 50000000],
        B' := 18454 / 25,
        cert := { m := 1476, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 14), .pdd (163 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((2, 15), .pdd (16) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((2, 16), .pdd (79 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((2, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 11), .pdd (251 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 12), .pdd (449 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 13), .pdd (43) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 14), .pdd (42) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 10), .pdd (149) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 11), .pdd (129) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 12), .pdd (115) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (111) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((12, 4), .pdd (1100000) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 5), .pdd (283000) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 6), .pdd (131000) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 7), .pdd (80700) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((13, 4), .pdd (1630000) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((13, 5), .pdd (420000) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((13, 6), .pdd (195000) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 3068800000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000],
        ds := [1439 / 10000000, 3863 / 5000000, 5151 / 5000000, 13737 / 10000000, 18317 / 10000000, 24423 / 10000000, 8141 / 2500000, 43419 / 10000000, 14473 / 2500000, 7719 / 1000000, 102921 / 10000000, 137229 / 10000000, 182973 / 10000000],
        B' := 72517 / 100,
        cert := { m := 1450, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 13), .pdd (151 / 10) { m := 1476, r := 0, t := 1 } 739 0 0 1),
        ((2, 14), .pdd (74 / 5) { m := 1476, r := 0, t := 1 } 739 0 0 1),
        ((2, 15), .pdd (73 / 5) { m := 1476, r := 0, t := 1 } 739 0 0 1),
        ((2, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1442, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 782250000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000],
        ds := [2559 / 10000000, 7679 / 10000000, 10287 / 10000000, 3429 / 2500000, 1143 / 625000, 4877 / 2000000, 16257 / 5000000, 43353 / 10000000, 14451 / 2500000, 77073 / 10000000, 20553 / 2000000, 6851 / 500000, 91347 / 5000000],
        B' := 17998 / 25,
        cert := { m := 1439, r := 21 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (14 / 5) { m := 1450, r := 0, t := 1 } 726 0 0 1),
        ((1, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1442, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_G_m3_i0_r5_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid3_nineteen_W_G (some B_mid2_nineteen_W_G) caps_19_w19_2 chain_19_G_m3_i0_r5 = true := by
  decide +kernel

def chain_19_G_m3_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 7878608400 / 44261,
  Dcell := 54561,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000],
    B' := 86823 / 100,
    cert := { m := 1736, r := 23 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 2173300000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 3 / 340, 2 / 125, 47 / 2000, 4 / 125, 83 / 2000, 19 / 400, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500],
        ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 62477 / 100000000, 83303 / 100000000, 111071 / 100000000, 29619 / 20000000, 9873 / 5000000, 3291 / 1250000, 351041 / 100000000, 93611 / 20000000, 486701 / 50000000],
        B' := 84307 / 100,
        cert := { m := 1686, r := 7 / 50, t := 4 }
      },
      closures := [
        ((4, 13), .pdd (104 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .pdd (122 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 15), .pdd (141 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 12), .pdd (403 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 13), .pdd (97 / 2) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 14), .pdd (57) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 10), .pdd (567 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 11), .pdd (354 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 12), .pdd (437 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 13), .pdd (105) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 9), .pdd (931 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 10), .pdd (115) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 11), .pdd (144) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 12), .pdd (177) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 8), .pdd (178) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 9), .pdd (229) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 10), .pdd (283) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 11), .pdd (353) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 8), .pdd (441) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 9), .pdd (567) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 10), .pdd (700) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 7), .pdd (536) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 8), .pdd (722) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 9), .pdd (927) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 7), .pdd (1740) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 8), .pdd (2340) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 6), .pdd (1560) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 7), .pdd (2230) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 153850000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 23 / 2000, 39 / 2000, 57 / 2000, 73 / 2000, 9 / 200, 53 / 1000, 131 / 2000, 137 / 2000, 41 / 500, 41 / 500],
        ds := [2769 / 100000000, 4787 / 50000000, 811 / 2000000, 3567 / 5000000, 95121 / 100000000, 31707 / 25000000, 33821 / 20000000, 112737 / 50000000, 300633 / 100000000, 80169 / 20000000, 534461 / 100000000, 142523 / 20000000],
        B' := 16573 / 20,
        cert := { m := 1657, r := 3 / 10, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (82 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 12), .pdd (273 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (31) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .pdd (347 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((5, 11), .pdd (519 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 12), .pdd (599 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 13), .pdd (681 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((6, 9), .pdd (927 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 10), .pdd (104) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 11), .pdd (120) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 12), .pdd (138) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 13), .pdd (157) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 8), .pdd (179) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 9), .pdd (203) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 10), .pdd (227) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 11), .pdd (262) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 12), .pdd (303) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 8), .pdd (394) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 9), .pdd (448) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 10), .pdd (502) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 11), .pdd (578) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 7), .pdd (591) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 8), .pdd (681) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 9), .pdd (774) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 10), .pdd (866) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 6), .pdd (1390) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 7), .pdd (1610) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 8), .pdd (1860) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 9), .pdd (2110) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 6), .pdd (2220) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 7), .pdd (2570) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 8), .pdd (2960) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 33699000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 29 / 2000, 47 / 2000, 67 / 2000, 43 / 1000, 53 / 1000, 8 / 125, 131 / 2000, 41 / 500, 41 / 500, 12 / 125],
        ds := [2769 / 100000000, 4787 / 50000000, 71747 / 100000000, 9661 / 10000000, 64407 / 50000000, 171753 / 100000000, 57251 / 25000000, 305339 / 100000000, 407119 / 100000000, 271413 / 50000000, 90471 / 12500000, 9967 / 1000000],
        B' := 797,
        cert := { m := 1594, r := 0, t := 1 }
      },
      closures := [
        ((3, 14), .pdd (83 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 15), .pdd (18) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 12), .pdd (32) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (176 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .pdd (383 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((5, 10), .pdd (563 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 11), .pdd (619 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 12), .pdd (344 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 13), .pdd (757 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((6, 9), .pdd (115) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 10), .pdd (122) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 11), .pdd (134) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 12), .pdd (149) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 13), .pdd (164) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 8), .pdd (225) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 9), .pdd (238) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 10), .pdd (252) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 11), .pdd (278) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 12), .pdd (309) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 7), .pdd (2077 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 8), .pdd (437) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 9), .pdd (463) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 10), .pdd (490) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 11), .pdd (539) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 6), .pdd (1720) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 7), .pdd (1770) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 8), .pdd (1860) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 9), .pdd (1970) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 5), .pdd (8500) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 6), .pdd (8100) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 7), .pdd (8320) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 1204000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 3 / 100, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 53 / 500],
        ds := [2769 / 100000000, 26127 / 100000000, 44407 / 50000000, 118419 / 100000000, 157893 / 100000000, 8421 / 4000000, 280701 / 100000000, 93567 / 25000000, 19961 / 4000000, 665367 / 100000000, 221789 / 25000000, 9463 / 800000],
        B' := 76833 / 100,
        cert := { m := 1536, r := 33 / 50, t := 6 }
      },
      closures := [
        ((2, 16), .pdd (66 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((2, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 13), .pdd (269 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 14), .pdd (138 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 15), .pdd (142 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 10), .pdd (281 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 11), .pdd (56) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 12), .pdd (286 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (293 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .pdd (601 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((5, 9), .pdd (135) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 10), .pdd (126) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 11), .pdd (126) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 12), .pdd (128) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 13), .pdd (132) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((6, 8), .pdd (341) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 9), .pdd (310) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 10), .pdd (290) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 11), .pdd (288) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 12), .pdd (295) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 13), .pdd (302) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 7), .pdd (853) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 8), .pdd (736) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 9), .pdd (669) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 10), .pdd (626) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 11), .pdd (623) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 12), .pdd (636) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 6), .pdd (2260) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 7), .pdd (1780) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 8), .pdd (1540) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 9), .pdd (1390) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 10), .pdd (1310) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 11), .pdd (1300) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 6), .pdd (4420) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 7), .pdd (3490) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 8), .pdd (3010) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 9), .pdd (2730) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 10), .pdd (2560) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 5), .pdd (12300) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 6), .pdd (8100) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 7), .pdd (6390) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 8), .pdd (5520) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 9), .pdd (5010) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 5), .pdd (21400) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 6), .pdd (14100) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 7), .pdd (11100) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 8), .pdd (9600) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 5), .pdd (51400) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 6), .pdd (33900) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 7), .pdd (26700) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 58933000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 3 / 200, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000],
        ds := [4899 / 100000000, 79719 / 100000000, 106293 / 100000000, 35431 / 25000000, 94483 / 50000000, 50391 / 20000000, 16797 / 5000000, 447921 / 100000000, 149307 / 25000000, 159261 / 20000000, 53087 / 5000000, 707827 / 50000000],
        B' := 2941 / 4,
        cert := { m := 1470, r := 1 / 2, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 14), .pdd (86 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((2, 15), .pdd (84 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((2, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 11), .pdd (501 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 12), .pdd (237 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 13), .pdd (228 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 14), .pdd (443 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 10), .pdd (142) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 11), .pdd (129) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 12), .pdd (122) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (117) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((12, 4), .pdd (973000) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 5), .pdd (257000) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 6), .pdd (121000) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((12, 7), .pdd (75300) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 1811000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000],
        ds := [2559 / 10000000, 7679 / 10000000, 10593 / 10000000, 3531 / 2500000, 1177 / 625000, 2511 / 1000000, 33481 / 10000000, 22321 / 5000000, 59523 / 10000000, 15873 / 2000000, 5291 / 500000, 70547 / 5000000],
        B' := 36011 / 50,
        cert := { m := 1440, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (451 / 100) { m := 1470, r := 0, t := 1 } 736 2 37 100),
        ((1, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 13), .pdd (27 / 2) { m := 1470, r := 0, t := 1 } 736 0 0 1),
        ((2, 14), .pdd (67 / 5) { m := 1470, r := 0, t := 1 } 736 0 0 1),
        ((2, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1442, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_G_m3_i0_r6_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid3_nineteen_W_G (some B_mid2_nineteen_W_G) caps_19_w19_2 chain_19_G_m3_i0_r6 = true := by
  decide +kernel

def chain_19_G_m3_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 133936198400 / 35347,
  Dcell := 927536,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000],
    B' := 21272 / 25,
    cert := { m := 1701, r := 19 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 279350000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 23 / 2000, 19 / 1000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 63 / 1000, 131 / 2000, 2 / 25],
        ds := [2769 / 100000000, 4787 / 50000000, 811 / 2000000, 42697 / 50000000, 113859 / 100000000, 37953 / 25000000, 12651 / 6250000, 269889 / 100000000, 359853 / 100000000, 119951 / 25000000, 168763 / 20000000],
        B' := 19861 / 25,
        cert := { m := 1588, r := 22 / 25, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (143 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 16), .pdd (79 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (273 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .pdd (31) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((5, 11), .pdd (429 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 12), .pdd (503 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 13), .pdd (579 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((6, 10), .pdd (449 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 11), .pdd (108) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 12), .pdd (127) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 13), .pdd (146) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 9), .pdd (163) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 10), .pdd (201) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 11), .pdd (242) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 12), .pdd (284) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 8), .pdd (260) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 9), .pdd (321) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 10), .pdd (397) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 11), .pdd (477) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 7), .pdd (2076 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 8), .pdd (507) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 9), .pdd (627) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 10), .pdd (776) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 7), .pdd (1170) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 8), .pdd (1430) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 9), .pdd (1770) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 6), .pdd (1400) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 7), .pdd (1760) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 8), .pdd (2150) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 734450000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 9 / 1000, 21 / 1000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500],
        ds := [2769 / 100000000, 14813 / 50000000, 111723 / 100000000, 29793 / 20000000, 198621 / 100000000, 264829 / 100000000, 176553 / 50000000, 58851 / 12500000, 19617 / 3125000, 6539 / 781250, 111599 / 10000000],
        B' := 36721 / 50,
        cert := { m := 1468, r := 21 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (68 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((2, 16), .pdd (139 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((2, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 12), .pdd (269 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 13), .pdd (136 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 14), .pdd (277 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 15), .pdd (283 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 10), .pdd (591 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 11), .pdd (297 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 12), .pdd (60) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (304 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .pdd (619 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((5, 9), .pdd (145) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 10), .pdd (144) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 11), .pdd (144) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 12), .pdd (146) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 13), .pdd (148) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((6, 8), .pdd (354) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 9), .pdd (332) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 10), .pdd (330) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 11), .pdd (331) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 12), .pdd (335) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 13), .pdd (339) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 7), .pdd (889) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 8), .pdd (764) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 9), .pdd (717) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 10), .pdd (712) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 11), .pdd (715) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 12), .pdd (722) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 6), .pdd (2370) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 7), .pdd (1850) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 8), .pdd (1590) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 9), .pdd (1500) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 10), .pdd (1490) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 11), .pdd (1490) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 6), .pdd (4640) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 7), .pdd (3640) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 8), .pdd (3120) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 9), .pdd (2930) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 10), .pdd (2910) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 5), .pdd (13000) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 6), .pdd (8510) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 7), .pdd (6660) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 8), .pdd (5720) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 9), .pdd (5380) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 5), .pdd (22700) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 6), .pdd (14800) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 7), .pdd (11600) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((11, 8), .pdd (9960) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 1325000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500],
        ds := [2559 / 10000000, 7679 / 10000000, 5491 / 5000000, 14643 / 10000000, 4881 / 2500000, 26033 / 10000000, 34711 / 10000000, 23141 / 5000000, 6171 / 1000000, 2057 / 250000, 109707 / 10000000],
        B' := 70571 / 100,
        cert := { m := 1411, r := 21 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (113 / 25) { m := 1468, r := 0, t := 1 } 735 0 0 1),
        ((1, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 13), .pdd (27 / 2) { m := 1468, r := 0, t := 1 } 735 0 0 1),
        ((2, 14), .pdd (67 / 5) { m := 1468, r := 0, t := 1 } 735 0 0 1),
        ((2, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 11), .pdd (38) { m := 1468, r := 0, t := 1 } 735 0 0 1),
        ((3, 12), .pdd (371 / 10) { m := 1468, r := 0, t := 1 } 735 0 0 1),
        ((3, 13), .pdd (73 / 2) { m := 1468, r := 0, t := 1 } 735 0 0 1),
        ((3, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_G_m3_i0_r7_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid3_nineteen_W_G (some B_mid2_nineteen_W_G) caps_19_w19_2 chain_19_G_m3_i0_r7 = true := by
  decide +kernel

def chain_19_G_m3_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 75980724120 / 937,
  Dcell := 15785469,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000],
    B' := 82953 / 100,
    cert := { m := 1659, r := 3 / 50, t := 2 }
  },
  steps := [
    {
      lamPrev := 23475000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 3 / 200, 47 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 3 / 50, 131 / 2000, 81 / 1000],
        ds := [2769 / 100000000, 4787 / 50000000, 38823 / 50000000, 3667 / 3125000, 156459 / 100000000, 208613 / 100000000, 278151 / 100000000, 370869 / 100000000, 494493 / 100000000, 908209 / 100000000],
        B' := 74783 / 100,
        cert := { m := 1495, r := 33 / 50, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (86 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 15), .pdd (37 / 2) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 12), .pdd (173 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (379 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .pdd (411 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((5, 10), .pdd (561 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 11), .pdd (313 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 12), .pdd (69) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 13), .pdd (151 / 2) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((6, 9), .pdd (116) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 10), .pdd (131) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 11), .pdd (146) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 12), .pdd (162) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 13), .pdd (177) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 8), .pdd (210) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 9), .pdd (240) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 10), .pdd (272) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 11), .pdd (303) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 12), .pdd (334) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 7), .pdd (419) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 8), .pdd (488) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 9), .pdd (559) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 10), .pdd (632) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 11), .pdd (705) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 7), .pdd (1030) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 8), .pdd (1190) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 9), .pdd (1370) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 10), .pdd (1540) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 6), .pdd (1400) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 7), .pdd (1550) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 8), .pdd (1810) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((10, 9), .pdd (2070) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 4321900000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000],
        ds := [1439 / 10000000, 8581 / 10000000, 5721 / 5000000, 1907 / 1250000, 10171 / 5000000, 27123 / 10000000, 9041 / 2500000, 48219 / 10000000, 64293 / 10000000, 21431 / 2500000],
        B' := 17331 / 25,
        cert := { m := 1386, r := 12 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (449 / 50) { m := 1495, r := 3 / 5, t := 2 } 748 1 1 10),
        ((1, 18), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 13), .pdd (147 / 5) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((2, 14), .pdd (137 / 5) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((2, 15), .pdd (26) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((2, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 11), .pdd (963 / 10) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((3, 12), .pdd (432 / 5) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((3, 13), .pdd (793 / 10) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((3, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 10), .pdd (284) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((4, 11), .pdd (247) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((4, 12), .pdd (222) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((4, 13), .pdd (204) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((4, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((5, 9), .pdd (827) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((5, 10), .pdd (691) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((5, 11), .pdd (601) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((5, 12), .pdd (540) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((5, 13), .pdd (495) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((5, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((6, 8), .pdd (2420) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((6, 9), .pdd (1900) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((6, 10), .pdd (1590) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((6, 11), .pdd (1380) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((6, 12), .pdd (1240) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((6, 13), .pdd (1140) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((7, 7), .pdd (7290) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((7, 8), .pdd (5220) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((7, 9), .pdd (4100) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((7, 10), .pdd (3420) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((7, 11), .pdd (2980) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((7, 12), .pdd (2670) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((8, 6), .pdd (26100) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((8, 7), .pdd (15200) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((8, 8), .pdd (10900) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((8, 9), .pdd (8550) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((8, 10), .pdd (7140) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((8, 11), .pdd (6220) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((9, 6), .pdd (51200) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((9, 7), .pdd (29800) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((9, 8), .pdd (21300) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((9, 9), .pdd (16800) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((9, 10), .pdd (14000) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((10, 5), .pdd (231000) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((10, 6), .pdd (93800) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((10, 7), .pdd (54600) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((10, 8), .pdd (39100) { m := 1495, r := 0, t := 1 } 748 0 0 1),
        ((10, 9), .pdd (30700) { m := 1495, r := 0, t := 1 } 748 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m3_i0_r8_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid3_nineteen_W_G (some B_mid2_nineteen_W_G) caps_19_w19_2 chain_19_G_m3_i0_r8 = true := by
  decide +kernel

def chain_19_G_m3_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 25495440312400 / 11127,
  Dcell := 353122442,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000],
    B' := 807,
    cert := { m := 1614, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 1735800000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 131 / 2000, 31 / 400],
        ds := [2769 / 100000000, 26127 / 100000000, 3609 / 3125000, 20369 / 12500000, 21727 / 10000000, 144847 / 50000000, 386259 / 100000000, 128753 / 25000000, 686683 / 100000000],
        B' := 17572 / 25,
        cert := { m := 1405, r := 19 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (119 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((2, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 13), .pdd (119 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 14), .pdd (247 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 15), .pdd (51 / 2) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 11), .pdd (521 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 12), .pdd (539 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (557 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .pdd (577 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((5, 9), .pdd (103) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 10), .pdd (105) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 11), .pdd (109) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 12), .pdd (113) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 13), .pdd (116) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((6, 8), .pdd (231) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 9), .pdd (235) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 10), .pdd (242) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 11), .pdd (250) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 12), .pdd (258) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 13), .pdd (267) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 7), .pdd (500) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 8), .pdd (499) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 9), .pdd (508) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 10), .pdd (522) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 11), .pdd (539) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 12), .pdd (558) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 7), .pdd (1110) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 8), .pdd (1110) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 9), .pdd (1130) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 10), .pdd (1160) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 11), .pdd (1200) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 6), .pdd (2140) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 7), .pdd (2040) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 8), .pdd (2040) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 9), .pdd (2080) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((9, 10), .pdd (2140) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m3_i0_r9_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid3_nineteen_W_G (some B_mid2_nineteen_W_G) caps_19_w19_2 chain_19_G_m3_i0_r9 = true := by
  decide +kernel

def chain_19_G_m3_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 809307081719800 / 1277,
  Dcell := 11209239359,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000],
    B' := 1605 / 2,
    cert := { m := 1605, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 123950000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 250, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000],
        ds := [2769 / 100000000, 6853 / 12500000, 125419 / 100000000, 83613 / 50000000, 222969 / 100000000, 297293 / 100000000, 396391 / 100000000, 264261 / 50000000],
        B' := 17498 / 25,
        cert := { m := 1399, r := 21 / 25, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (163 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((2, 15), .pdd (161 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((2, 16), .pdd (161 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((2, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 11), .pdd (383 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 12), .pdd (371 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 13), .pdd (363 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 14), .pdd (179 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 10), .pdd (103) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 11), .pdd (983 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 12), .pdd (476 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (466 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((5, 9), .pdd (268) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 10), .pdd (250) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 11), .pdd (239) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 12), .pdd (231) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 13), .pdd (227) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((6, 8), .pdd (682) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 9), .pdd (616) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 10), .pdd (575) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 11), .pdd (549) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 12), .pdd (531) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 13), .pdd (520) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 7), .pdd (1720) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 8), .pdd (1470) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 9), .pdd (1330) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 10), .pdd (1240) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 11), .pdd (1180) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 12), .pdd (1150) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 6), .pdd (4620) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 7), .pdd (3590) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 8), .pdd (3070) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 9), .pdd (2770) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 10), .pdd (2590) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((8, 11), .pdd (2470) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_m3_i0_r10_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid3_nineteen_W_G (some B_mid2_nineteen_W_G) caps_19_w19_2 chain_19_G_m3_i0_r10 = true := by
  decide +kernel

def chain_19_G_m3_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 16821193384902823600 / 1703,
  Dcell := 116490258898219,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000],
    B' := 20818 / 25,
    cert := { m := 1665, r := 11 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 1990000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400],
        ds := [2769 / 100000000, 26127 / 100000000, 3609 / 3125000, 180481 / 100000000, 121317 / 50000000, 323513 / 100000000, 431351 / 100000000],
        B' := 18663 / 25,
        cert := { m := 1493, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 16), .pdd (57 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((2, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 13), .pdd (113 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 14), .pdd (47 / 2) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 15), .pdd (122 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 11), .pdd (489 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 12), .pdd (254 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 13), .pdd (264 / 5) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 14), .pdd (549 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((5, 9), .pdd (949 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 10), .pdd (983 / 10) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 11), .pdd (102) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 12), .pdd (106) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 13), .pdd (110) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((5, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((6, 8), .pdd (212) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 9), .pdd (218) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 10), .pdd (226) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 11), .pdd (234) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 12), .pdd (244) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((6, 13), .pdd (253) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 7), .pdd (453) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 8), .pdd (457) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 9), .pdd (470) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 10), .pdd (487) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 11), .pdd (506) { m := 1498, r := 0, t := 1 } 749 0 0 1),
        ((7, 12), .pdd (526) { m := 1498, r := 0, t := 1 } 749 0 0 1)
      ]
    },
    {
      lamPrev := 228160000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400],
        ds := [2559 / 10000000, 7679 / 10000000, 12651 / 10000000, 16869 / 10000000, 22493 / 10000000, 29991 / 10000000, 39989 / 10000000],
        B' := 71709 / 100,
        cert := { m := 1434, r := 9 / 50, t := 2 }
      },
      closures := [
        ((1, 16), .pdd (131 / 10) { m := 1493, r := 0, t := 1 } 747 0 0 1),
        ((1, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 13), .pdd (262 / 5) { m := 1493, r := 0, t := 1 } 747 0 0 1),
        ((2, 14), .pdd (233 / 5) { m := 1493, r := 0, t := 1 } 747 0 0 1),
        ((2, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 11), .pdd (194) { m := 1493, r := 0, t := 1 } 747 0 0 1),
        ((3, 12), .pdd (163) { m := 1493, r := 0, t := 1 } 747 0 0 1),
        ((3, 13), .pdd (141) { m := 1493, r := 0, t := 1 } 747 0 0 1),
        ((3, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1442, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 10), .pdd (618) { m := 1493, r := 0, t := 1 } 747 0 0 1),
        ((4, 11), .pdd (498) { m := 1493, r := 0, t := 1 } 747 0 0 1),
        ((4, 12), .pdd (419) { m := 1493, r := 0, t := 1 } 747 0 0 1),
        ((4, 13), .pdd (363) { m := 1493, r := 0, t := 1 } 747 0 0 1),
        ((4, 14), .dmax { m := 1442, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1442, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_G_m3_i0_r11_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_mid3_nineteen_W_G (some B_mid2_nineteen_W_G) caps_19_w19_2 chain_19_G_m3_i0_r11 = true := by
  decide +kernel

private def Wlo_19_G_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_19_G_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 19 / 2

private def capsOf_19_G_m3 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_19_w19_2

private def chainOf_19_G_m3 (iv : Fin 1) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_19_G_m3_i0_r5
  | _, 1 => chain_19_G_m3_i0_r6
  | _, 2 => chain_19_G_m3_i0_r7
  | _, 3 => chain_19_G_m3_i0_r8
  | _, 4 => chain_19_G_m3_i0_r9
  | _, 5 => chain_19_G_m3_i0_r10
  | _, _ => chain_19_G_m3_i0_r11

private def ivList_19_G_m3 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_nineteen_W_G_m3
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 19 GenumCaps.genumCaps19)
    (hprime_divs : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_nineteen_W_G.toFinset, q ∣ speedProd v)
    (v : Fin 19 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid3_nineteen_W_G : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_nineteen_W_G primes_nineteen_W_G
    716 0 0 1 modulus_nineteen_W_G primes_nineteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_nineteen_W_G.toFinset, q) = NQ_nineteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_nineteen_W_G_eq.symm)
  have hdvd : 232792560 * NQ_nineteen_W_G ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_19_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 19) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_nineteen_W_G) (Q := primes_nineteen_W_G.toFinset) (facs := facsBase19)
    (tab := GcdShiftGen.dmaxTable 19) (Mn := StagedCells.sharpM_19)
    (B_mid := B_mid3_nineteen_W_G) (B_prior := (some B_mid2_nineteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_19_ok hdvd GcdShiftGen.checkDmaxTable_19_ok sharpM_19_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_nineteen_W_G_m2 hprev hgenum hprime_divs v hv hprim)
    ivList_19_G_m3 Wlo_19_G_m3 Whi_19_G_m3 capsOf_19_G_m3 (fun _ => Fin 7) chainOf_19_G_m3
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_19_G_m3], by norm_num [Wlo_19_G_m3]; linarith, by norm_num [Whi_19_G_m3]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hpart := exists_dual_basis_genum_19 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_19_zero_4 a hra ha_le; omega
      · have hrow : effCapG_19 5 a ≤ 899 := effCapG_19_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_19_G_m3 iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m3 iv ⟨0, by omega⟩).Dcell = 899 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 6 a ≤ 54561 := effCapG_19_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_19_G_m3 iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m3 iv ⟨1, by omega⟩).Dcell = 54561 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 7 a ≤ 927536 := effCapG_19_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_19_G_m3 iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m3 iv ⟨2, by omega⟩).Dcell = 927536 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 8 a ≤ 15785469 := effCapG_19_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_19_G_m3 iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m3 iv ⟨3, by omega⟩).Dcell = 15785469 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 9 a ≤ 353122442 := effCapG_19_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_19_G_m3 iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m3 iv ⟨4, by omega⟩).Dcell = 353122442 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 10 a ≤ 11209239359 := effCapG_19_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_19_G_m3 iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m3 iv ⟨5, by omega⟩).Dcell = 11209239359 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 11 a ≤ 116490258898219 := effCapG_19_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_19_G_m3 iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        have hDc_eq : (chainOf_19_G_m3 iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_19_G_m3 iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_19_G_m3 iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_19_G_m3 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_19_G_m3_i0_r5 from rfl]; dsimp only [chain_19_G_m3_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (55229 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m3 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_19_G_m3_i0_r6 from rfl]; dsimp only [chain_19_G_m3_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (44261 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m3 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_19_G_m3_i0_r7 from rfl]; dsimp only [chain_19_G_m3_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (35347 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m3 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_19_G_m3_i0_r8 from rfl]; dsimp only [chain_19_G_m3_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2811 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m3 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_19_G_m3_i0_r9 from rfl]; dsimp only [chain_19_G_m3_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (11127 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m3 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_19_G_m3_i0_r10 from rfl]; dsimp only [chain_19_G_m3_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (1277 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_19_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G_m3 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_19_G_m3_i0_r11 from rfl]; dsimp only [chain_19_G_m3_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (1703 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_19_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_19_w19_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_19_G_m3, caps_19_w19_2] using hRle) (by simpa [capsOf_19_G_m3, caps_19_w19_2] using hcap_ne) s hs
      simpa [Whi_19_G_m3] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_19_G_m3_i0_r5_ok
      · exact chain_19_G_m3_i0_r6_ok
      · exact chain_19_G_m3_i0_r7_ok
      · exact chain_19_G_m3_i0_r8_ok
      · exact chain_19_G_m3_i0_r9_ok
      · exact chain_19_G_m3_i0_r10_ok
      · exact chain_19_G_m3_i0_r11_ok

def caps_19_w11_4_pairs : List (ℕ × ℕ) :=
  [(1, 125), (2, 125), (3, 125), (127, 4000), (161, 4000), (199, 4000), (3, 50), (283, 4000), (331, 4000), (191, 2000), (11, 100), (63, 500), (577, 4000), (663, 4000), (383, 2000), (449, 2000), (1079, 4000), (0, 1)]
def caps_19_w11_4 : List ℚ := ratCapsToList caps_19_w11_4_pairs
theorem caps_19_w11_4_ok : checkRatCapsNat 19 128 11 4 caps_19_w11_4_pairs = true := by
  decide +kernel

def chain_19_G_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 129815600 / 55229,
  Dcell := 899,
  W_lo := 1 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40, 13 / 140],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000, 1198859 / 100000000],
    B' := 173829 / 200,
    cert := { m := 1738, r := 29 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 2987000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 3 / 340, 2 / 125, 47 / 2000, 17 / 500, 43 / 1000, 103 / 2000, 107 / 2000, 131 / 2000, 139 / 2000, 41 / 500, 13 / 140],
        ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 67977 / 100000000, 22659 / 25000000, 120849 / 100000000, 161133 / 100000000, 53711 / 25000000, 286459 / 100000000, 190973 / 50000000, 254631 / 50000000, 679017 / 100000000, 905357 / 100000000],
        B' := 168733 / 200,
        cert := { m := 1687, r := 33 / 100, t := 4 }
      },
      closures := [
        ((4, 13), .pdd (199 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (14 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .pdd (94 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (317 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (233 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .pdd (653 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (64 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (409 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (121 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (889 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (61 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (539 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (431 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (64 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (161 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (163 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (23 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (92 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (197 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (97 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (197 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (174 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (663 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (163 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (331 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (521 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (171 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (211 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (42 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (138 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 204370000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 23 / 2000, 39 / 2000, 57 / 2000, 79 / 2000, 99 / 2000, 109 / 2000, 131 / 2000, 153 / 2000, 41 / 500, 173 / 2000, 53 / 500],
        ds := [2769 / 100000000, 4787 / 50000000, 811 / 2000000, 19887 / 25000000, 6629 / 6250000, 141419 / 100000000, 188559 / 100000000, 62853 / 25000000, 20951 / 6250000, 89391 / 20000000, 29797 / 5000000, 794587 / 100000000, 1501349 / 100000000],
        B' := 163623 / 200,
        cert := { m := 1636, r := 23 / 100, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (11 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .pdd (69 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (54 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (3) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (401 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 11), .pdd (86 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (119 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (33 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .pdd (881 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (71 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (91 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (671 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (929 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (129 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (13 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (291 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (233 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (137 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (19) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (199 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (837 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (15) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (24) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (177 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (186 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (78 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (28) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (224 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (519 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (69 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (289 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (259 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (61 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (162 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (68) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (387 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (297 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (394 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 5), .pdd (931 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 6), .pdd (357 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 13881000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 3 / 200, 53 / 2000, 7 / 200, 6 / 125, 57 / 1000, 131 / 2000, 41 / 500, 41 / 500, 207 / 2000, 53 / 500, 53 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 16461 / 25000000, 87793 / 100000000, 58529 / 50000000, 78039 / 50000000, 26013 / 12500000, 277473 / 100000000, 92491 / 25000000, 246643 / 50000000, 131543 / 20000000, 438477 / 50000000, 146159 / 12500000],
        B' := 161121 / 200,
        cert := { m := 1611, r := 21 / 100, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (39 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (49 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (151 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 11), .pdd (229 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (297 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (389 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (247 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 10), .pdd (199 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (541 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (7) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (229 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (161 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (51 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (739 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (13) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (17) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (393 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (703 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (111 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (161 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (219 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (142 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (427 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (153 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (121 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (351 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (477 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (613 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (66 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (118 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (373 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (54) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (181 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (194 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (347 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (110) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 5), .pdd (194 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (221 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (237 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (849 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (197 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (561 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (120) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 3719900000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 125, 19 / 1000, 57 / 2000, 161 / 4000, 199 / 4000, 3 / 50, 283 / 4000, 41 / 500, 191 / 2000, 53 / 500, 53 / 500, 16 / 125],
        ds := [2769 / 100000000, 22827 / 100000000, 1111 / 1250000, 118507 / 100000000, 15801 / 10000000, 210681 / 100000000, 70227 / 25000000, 23409 / 6250000, 499393 / 100000000, 332929 / 50000000, 887811 / 100000000, 1183749 / 100000000, 1029497 / 50000000],
        B' := 30613 / 40,
        cert := { m := 1530, r := 13 / 20, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (177 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 13), .pdd (21 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (261 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (79 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 11), .pdd (77 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (193 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (123 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (61 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (7 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (483 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (63 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (789 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (101 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (517 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (769 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (53 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (139 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (87 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (221 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (162 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (107 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (16) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (22) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (144 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (36) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (133 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (129 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (213 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (317 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (219 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (286 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 5), .pdd (893 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (22) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (85 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (352 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (105) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 5), .pdd (17) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (209 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (404 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (134) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 4), .pdd (31 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 5), .pdd (567 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 6), .pdd (139) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 53581000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 3 / 200, 3 / 125, 127 / 4000, 161 / 4000, 199 / 4000, 3 / 50, 283 / 4000, 331 / 4000, 191 / 2000, 11 / 100, 63 / 500, 577 / 4000],
        ds := [3599 / 100000000, 86391 / 100000000, 7563 / 6250000, 32269 / 20000000, 215127 / 100000000, 71709 / 25000000, 382449 / 100000000, 509933 / 100000000, 679911 / 100000000, 226637 / 25000000, 1208731 / 100000000, 805821 / 50000000, 2148857 / 100000000],
        B' := 72047 / 100,
        cert := { m := 1440, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 14), .pdd (217 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .pdd (123 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .pdd (11 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (93 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (209 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (487 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (559 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (831 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (191 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (107 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (25 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((9, 5), .pdd (843 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (130) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (179) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (231) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (282) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (333) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 4), .pdd (137) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 5), .pdd (247) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (380) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (525) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (676) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 4), .pdd (212) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (384) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (590) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (816) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 3), .pdd (107) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 4), .pdd (305) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 5), .pdd (552) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 6), .pdd (848) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 476960000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 161 / 4000, 199 / 4000, 3 / 50, 283 / 4000, 331 / 4000, 191 / 2000, 11 / 100, 63 / 500, 577 / 4000],
        ds := [2559 / 10000000, 7679 / 10000000, 12081 / 10000000, 16109 / 10000000, 21479 / 10000000, 28639 / 10000000, 19093 / 5000000, 10183 / 2000000, 67887 / 10000000, 90517 / 10000000, 12069 / 1000000, 160921 / 10000000, 107281 / 5000000],
        B' := 140623 / 200,
        cert := { m := 1406, r := 23 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (229 / 100) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((1, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 13), .pdd (289 / 50) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((2, 14), .pdd (611 / 100) { m := 1440, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_G_i0_r5_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w11_4 chain_19_G_i0_r5 = true := by
  decide +kernel

def chain_19_G_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 7878608400 / 44261,
  Dcell := 54561,
  W_lo := 1 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000],
    B' := 86823 / 100,
    cert := { m := 1736, r := 23 / 50, t := 4 }
  },
  steps := [
    {
      lamPrev := 2173300000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 3 / 340, 33 / 2000, 47 / 2000, 17 / 500, 43 / 1000, 101 / 2000, 53 / 1000, 131 / 2000, 137 / 2000, 41 / 500],
        ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 68439 / 100000000, 91253 / 100000000, 121671 / 100000000, 40557 / 25000000, 13519 / 6250000, 144203 / 50000000, 192271 / 50000000, 512723 / 100000000, 406309 / 50000000],
        B' := 41893 / 50,
        cert := { m := 1675, r := 18 / 25, t := 4 }
      },
      closures := [
        ((4, 13), .pdd (41 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (143 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .pdd (96 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (341 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (501 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .pdd (699 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (62 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (83 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (13 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (191 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (59 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (131 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (35 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (137 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (82 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (667 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (59 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (99 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (963 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (98 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (174 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (159 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (79 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (321 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (21 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (87 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (43) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (8) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (53 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 88880000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 1 / 80, 23 / 1000, 59 / 2000, 43 / 1000, 53 / 1000, 59 / 1000, 131 / 2000, 41 / 500, 41 / 500, 37 / 400],
        ds := [2769 / 100000000, 4787 / 50000000, 50149 / 100000000, 2841 / 3125000, 947 / 781250, 80811 / 50000000, 26937 / 12500000, 8979 / 3125000, 2993 / 781250, 255403 / 50000000, 27243 / 4000000, 9081 / 1000000],
        B' := 8059 / 10,
        cert := { m := 1611, r := 4 / 5, t := 6 }
      },
      closures := [
        ((3, 14), .pdd (189 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (241 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 9 / 10, t := 4 }),
        ((4, 12), .pdd (213 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (73 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (96 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .pdd (489 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (253 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (383 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (111 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (381 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 9), .pdd (139 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (439 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (133 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (963 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (66 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (82 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (144 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (227 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (69 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (199 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (391 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (8) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (141 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (221 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (168 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (911 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (187 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (164 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (517 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (103 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (66 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (271 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (238 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (77 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (397 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (406 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (194 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (142 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (364 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 3074800000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 161 / 4000, 199 / 4000, 3 / 50, 283 / 4000, 41 / 500, 191 / 2000, 53 / 500, 53 / 500],
        ds := [2769 / 100000000, 26127 / 100000000, 44407 / 50000000, 118419 / 100000000, 157893 / 100000000, 8421 / 4000000, 280701 / 100000000, 93567 / 25000000, 19961 / 4000000, 665367 / 100000000, 221789 / 25000000, 9463 / 800000],
        B' := 76833 / 100,
        cert := { m := 1536, r := 33 / 50, t := 6 }
      },
      closures := [
        ((2, 16), .pdd (7 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 13), .pdd (219 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (271 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (327 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 11), .pdd (301 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (511 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (633 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (323 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (449 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (123 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (409 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (21 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (118 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (71 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (989 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (27 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (18) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (23) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (146 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (49 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (147 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (41 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (281 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (187 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (59 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (58 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (39 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (293 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (204 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (279 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (113 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (111 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (186 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (56) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (779 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 5), .pdd (387 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (39 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (192 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (643 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (967 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 5), .pdd (147 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (371 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (73) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (122) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (41) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (103) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (203) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 58933000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 200, 3 / 125, 127 / 4000, 161 / 4000, 199 / 4000, 3 / 50, 283 / 4000, 331 / 4000, 191 / 2000, 11 / 100, 63 / 500],
        ds := [2769 / 100000000, 87221 / 100000000, 62257 / 50000000, 166019 / 100000000, 221359 / 100000000, 147573 / 50000000, 49191 / 12500000, 16397 / 3125000, 349803 / 50000000, 932809 / 100000000, 621873 / 50000000, 1658329 / 100000000],
        B' := 36239 / 50,
        cert := { m := 1449, r := 14 / 25, t := 8 }
      },
      closures := [
        ((2, 14), .pdd (21 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .pdd (119 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .pdd (267 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (333 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (401 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (471 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (271 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (176 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (171 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (103 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (121 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((9, 5), .pdd (302 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (981 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (141) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (187) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (234) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (282) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 4), .pdd (451 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 5), .pdd (177) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (288) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (414) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (549) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 4), .pdd (140) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (275) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (447) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (643) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 601860000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 161 / 4000, 199 / 4000, 3 / 50, 283 / 4000, 331 / 4000, 191 / 2000, 11 / 100, 63 / 500],
        ds := [2559 / 10000000, 7679 / 10000000, 6213 / 5000000, 2071 / 1250000, 22091 / 10000000, 5891 / 2000000, 19637 / 5000000, 26183 / 5000000, 34911 / 5000000, 11637 / 1250000, 3879 / 312500, 1293 / 78125],
        B' := 35253 / 50,
        cert := { m := 1410, r := 3 / 25, t := 2 }
      },
      closures := [
        ((1, 16), .pdd (56 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((1, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 13), .pdd (141 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 14), .pdd (597 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_G_i0_r6_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w11_4 chain_19_G_i0_r6 = true := by
  decide +kernel

def chain_19_G_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 133936198400 / 35347,
  Dcell := 927536,
  W_lo := 1 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000],
    B' := 6807 / 8,
    cert := { m := 1701, r := 3 / 4, t := 6 }
  },
  steps := [
    {
      lamPrev := 279350000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 23 / 2000, 19 / 1000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500],
        ds := [2769 / 100000000, 4787 / 50000000, 811 / 2000000, 42697 / 50000000, 113859 / 100000000, 37953 / 25000000, 12651 / 6250000, 269889 / 100000000, 359853 / 100000000, 119951 / 25000000, 486701 / 50000000],
        B' := 31723 / 40,
        cert := { m := 1586, r := 3 / 20, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (101 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .pdd (51 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (141 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (379 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .pdd (123 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (57 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (17 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (299 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .pdd (201 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (223 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (717 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (107 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (151 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (563 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (161 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (24) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (567 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (111 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (197 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (317 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (109 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (979 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (96 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (341 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (139 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (156 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (306 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (327 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (19) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (213 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 636670000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 100, 23 / 1000, 127 / 4000, 161 / 4000, 199 / 4000, 3 / 50, 283 / 4000, 331 / 4000, 191 / 2000, 53 / 500],
        ds := [2769 / 100000000, 18613 / 50000000, 60261 / 50000000, 160697 / 100000000, 214263 / 100000000, 57137 / 20000000, 190457 / 50000000, 253943 / 50000000, 338591 / 50000000, 90291 / 10000000, 1203881 / 100000000],
        B' := 145153 / 200,
        cert := { m := 1451, r := 53 / 100, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (37 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .pdd (43 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 12), .pdd (43 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (53 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (319 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (94 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (77 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (103 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (527 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (163 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (196 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (129 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (733 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (49 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (25 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (31 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (192 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (57 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (161 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (108 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (138 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (341 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (51 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (159 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (118 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (167 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (447 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (286 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (113 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (101 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (317 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (469 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (133 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (889 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 5), .pdd (947 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (21) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (188 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (294 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (87) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (123) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 5), .pdd (84 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (373 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (334 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (105) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (155) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 5), .pdd (32) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (709 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (127) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (199) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 533000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 161 / 4000, 199 / 4000, 3 / 50, 283 / 4000, 331 / 4000, 191 / 2000, 11 / 100],
        ds := [2559 / 10000000, 7679 / 10000000, 6399 / 5000000, 17091 / 10000000, 5697 / 2500000, 6077 / 2000000, 20257 / 5000000, 54019 / 10000000, 36013 / 5000000, 19207 / 2000000, 128047 / 10000000],
        B' := 138501 / 200,
        cert := { m := 1385, r := 1 / 100, t := 2 }
      },
      closures := [
        ((1, 16), .pdd (57 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((1, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 13), .pdd (144 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 14), .pdd (609 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (137 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (73 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (31 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((11, 4), .pdd (3210) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 5), .pdd (3090) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (3120) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (3190) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (3280) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_i0_r7_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w11_4 chain_19_G_i0_r7 = true := by
  decide +kernel

def chain_19_G_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 75980724120 / 937,
  Dcell := 15785469,
  W_lo := 1 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000],
    B' := 33181 / 40,
    cert := { m := 1659, r := 1 / 20, t := 2 }
  },
  steps := [
    {
      lamPrev := 23475000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 3 / 200, 47 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 13 / 200, 131 / 2000, 41 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 9449 / 12500000, 3667 / 3125000, 156459 / 100000000, 208613 / 100000000, 278151 / 100000000, 370869 / 100000000, 494493 / 100000000, 486701 / 50000000],
        B' := 29823 / 40,
        cert := { m := 1491, r := 3 / 20, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (43 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (21 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (263 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 12), .pdd (293 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (391 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (503 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 10), .pdd (279 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (104 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (583 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (779 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 9), .pdd (201 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (163 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (973 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (68 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (91 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (457 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (831 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (27 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (201 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (141 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (199 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (17 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (31 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (251 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (75 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (61 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (26) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (473 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (767 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (687 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (177 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (377 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (343 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 3410400000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 3 / 125, 127 / 4000, 161 / 4000, 199 / 4000, 3 / 50, 283 / 4000, 331 / 4000, 191 / 2000],
        ds := [1439 / 10000000, 8799 / 10000000, 6399 / 5000000, 27 / 15625, 4683 / 2000000, 31221 / 10000000, 10407 / 2500000, 3469 / 625000, 37003 / 5000000, 3947 / 400000],
        B' := 68273 / 100,
        cert := { m := 1365, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (183 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 13), .pdd (71 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 14), .pdd (389 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .pdd (211 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (771 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (173 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (957 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (173 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (99 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (111 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (123 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (176 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (206 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (471 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (264 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (117 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (64) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (387 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (453 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (104) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (116) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (129) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (105) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (133) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (161) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (188) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (215) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (241) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (163) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (209) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (264) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (319) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (374) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (427) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 5), .pdd (234) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (303) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (388) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (490) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (593) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (694) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 5), .pdd (416) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (540) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (690) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (872) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (1050) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_i0_r8_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w11_4 chain_19_G_i0_r8 = true := by
  decide +kernel

def chain_19_G_i0_r9 : WIntervalChainRat := {
  r := 9,
  X := 25495440312400 / 11127,
  Dcell := 353122442,
  W_lo := 1 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000],
    B' := 807,
    cert := { m := 1614, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 1735800000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 161 / 4000, 199 / 4000, 3 / 50, 69 / 1000, 41 / 500],
        ds := [2769 / 100000000, 26127 / 100000000, 3609 / 3125000, 180481 / 100000000, 243669 / 100000000, 81223 / 25000000, 43319 / 10000000, 577587 / 100000000, 785121 / 100000000],
        B' := 17407 / 25,
        cert := { m := 1392, r := 14 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (48 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 13), .pdd (123 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (151 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (181 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 11), .pdd (173 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (91 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (144 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (353 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (347 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (128 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (177 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (93 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (59 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (473 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (191 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (113 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (78 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (41 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (259 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (107 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (981 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (79 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (117 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (323 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (85 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (129 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (57 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (209 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (169 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (249 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (689 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (919 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (203 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (373 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (301 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (444 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_i0_r9_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w11_4 chain_19_G_i0_r9 = true := by
  decide +kernel

def chain_19_G_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 809307081719800 / 1277,
  Dcell := 11209239359,
  W_lo := 1 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000],
    B' := 160499 / 200,
    cert := { m := 1604, r := 99 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 123950000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 13 / 1000, 3 / 125, 127 / 4000, 161 / 4000, 199 / 4000, 3 / 50, 283 / 4000],
        ds := [2769 / 100000000, 64823 / 100000000, 139609 / 100000000, 93073 / 50000000, 49639 / 20000000, 330927 / 100000000, 110309 / 25000000, 117663 / 20000000],
        B' := 138443 / 200,
        cert := { m := 1384, r := 43 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (47 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .pdd (54 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .pdd (123 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (127 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (313 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (15 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (439 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .dmax { m := 1431, r := 9 / 10, t := 2 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (128 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (327 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (161 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (963 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (227 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (61 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (31 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (191 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (229 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (139 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (134 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (171 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (421 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (252 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (92 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (289 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (207 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (278 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (71) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (873 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (203 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (183 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (115 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (412 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (110) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (141) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_i0_r10_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w11_4 chain_19_G_i0_r10 = true := by
  decide +kernel

def chain_19_G_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 16821193384902823600 / 1703,
  Dcell := 116490258898219,
  W_lo := 1 / 2,
  W_hi := 11 / 4,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000],
    B' := 166543 / 200,
    cert := { m := 1665, r := 43 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 1990000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 161 / 4000, 199 / 4000, 3 / 50],
        ds := [2769 / 100000000, 26127 / 100000000, 3609 / 3125000, 180481 / 100000000, 67803 / 25000000, 361617 / 100000000, 482157 / 100000000],
        B' := 148669 / 200,
        cert := { m := 1486, r := 69 / 100, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (46 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 13), .pdd (233 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (287 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (173 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 11), .pdd (13 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (429 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (109 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (168 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (321 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (239 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (166 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (439 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (56 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (433 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (707 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (21 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (73 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (193 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (49 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (121 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (899 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (147 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (109 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (303 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (401 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 163370000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 161 / 4000, 199 / 4000, 3 / 50],
        ds := [2559 / 10000000, 7679 / 10000000, 6399 / 5000000, 27 / 15625, 24477 / 10000000, 16969 / 5000000, 45251 / 10000000],
        B' := 142719 / 200,
        cert := { m := 1427, r := 19 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (141 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((1, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 13), .pdd (15 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 14), .pdd (389 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (187 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (39 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (101 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (459 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (48) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (519 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_G_i0_r11_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w11_4 chain_19_G_i0_r11 = true := by
  decide +kernel

def caps_19_w5_1_pairs : List (ℕ × ℕ) :=
  [(1, 125), (2, 125), (3, 125), (127, 4000), (159, 4000), (193, 4000), (23, 400), (27, 400), (63, 800), (91, 1000), (209, 2000), (3, 25), (11, 80), (633, 4000), (733, 4000), (863, 4000), (521, 2000), (0, 1)]
def caps_19_w5_1 : List ℚ := ratCapsToList caps_19_w5_1_pairs
theorem caps_19_w5_1_ok : checkRatCapsNat 19 128 5 1 caps_19_w5_1_pairs = true := by
  decide +kernel

def chain_19_G_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 64907800 / 46939,
  Dcell := 899,
  W_lo := 11 / 4,
  W_hi := 5,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40, 13 / 140],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000, 1198859 / 100000000],
    B' := 172821 / 200,
    cert := { m := 1728, r := 21 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 2987000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 3 / 340, 2 / 125, 47 / 2000, 17 / 500, 43 / 1000, 103 / 2000, 107 / 2000, 131 / 2000, 139 / 2000, 41 / 500, 13 / 140],
        ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 67977 / 100000000, 22659 / 25000000, 120849 / 100000000, 161133 / 100000000, 53711 / 25000000, 286459 / 100000000, 190973 / 50000000, 254631 / 50000000, 679017 / 100000000, 905357 / 100000000],
        B' := 6709 / 8,
        cert := { m := 1677, r := 1 / 4, t := 4 }
      },
      closures := [
        ((4, 13), .pdd (199 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (14 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .pdd (94 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (317 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (233 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .pdd (653 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (64 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (409 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (121 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (889 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (61 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (539 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (431 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (64 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (161 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (163 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (23 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (92 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (197 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (97 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (197 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (174 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (663 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (163 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (331 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (521 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (171 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (211 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (42 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (138 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 204370000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 23 / 2000, 39 / 2000, 57 / 2000, 79 / 2000, 99 / 2000, 109 / 2000, 131 / 2000, 153 / 2000, 41 / 500, 173 / 2000, 53 / 500],
        ds := [2769 / 100000000, 4787 / 50000000, 811 / 2000000, 19887 / 25000000, 6629 / 6250000, 141419 / 100000000, 188559 / 100000000, 62853 / 25000000, 20951 / 6250000, 89391 / 20000000, 29797 / 5000000, 794587 / 100000000, 1501349 / 100000000],
        B' := 32523 / 40,
        cert := { m := 1626, r := 3 / 20, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (11 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .pdd (69 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (54 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (3) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (401 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 11), .pdd (86 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (119 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (33 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .pdd (881 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (71 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (91 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (671 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (929 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (129 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (13 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (291 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (233 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (137 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (19) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (199 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (837 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (15) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (24) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (177 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (186 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (78 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (28) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (224 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (519 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (69 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (289 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (259 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (61 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (162 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (68) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (387 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (297 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (394 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 5), .pdd (931 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 6), .pdd (357 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 13881000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 3 / 200, 53 / 2000, 7 / 200, 6 / 125, 57 / 1000, 131 / 2000, 63 / 800, 41 / 500, 207 / 2000, 53 / 500, 53 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 16461 / 25000000, 87793 / 100000000, 58529 / 50000000, 78039 / 50000000, 26013 / 12500000, 277473 / 100000000, 92491 / 25000000, 246643 / 50000000, 131543 / 20000000, 438477 / 50000000, 146159 / 12500000],
        B' := 160113 / 200,
        cert := { m := 1601, r := 13 / 100, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (39 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (49 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (151 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 11), .pdd (229 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (297 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (389 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (247 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 10), .pdd (199 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (541 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (7) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (229 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (161 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (51 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (739 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (13) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (17) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (393 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (703 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (111 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (161 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (219 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (142 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (427 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (153 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (121 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (351 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (477 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (174 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (149 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (134 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (423 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (307 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (181 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (194 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (347 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (110) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 5), .pdd (194 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (221 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (237 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (849 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (197 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (561 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (120) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 3719900000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 125, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 27 / 400, 63 / 800, 91 / 1000, 209 / 2000, 53 / 500, 16 / 125],
        ds := [2769 / 100000000, 22827 / 100000000, 1111 / 1250000, 118507 / 100000000, 15801 / 10000000, 210681 / 100000000, 70227 / 25000000, 23409 / 6250000, 499393 / 100000000, 332929 / 50000000, 887811 / 100000000, 1183749 / 100000000, 1029497 / 50000000],
        B' := 152057 / 200,
        cert := { m := 1520, r := 57 / 100, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (177 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 13), .pdd (21 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (261 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (79 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 11), .pdd (77 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (193 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (123 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (61 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (357 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (493 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (161 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (807 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (103 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (551 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (41 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (113 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (74 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (37 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (118 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (719 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (119 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (177 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (49 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (319 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (40) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (759 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (147 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (243 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (181 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (326 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 5), .pdd (53 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (26) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (503 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (833 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (124) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 5), .pdd (18) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (221 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (427 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (141) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 4), .pdd (31 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 5), .pdd (567 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 6), .pdd (139) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 53581000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 3 / 200, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 27 / 400, 63 / 800, 91 / 1000, 209 / 2000, 3 / 25, 11 / 80],
        ds := [3599 / 100000000, 41207 / 50000000, 54943 / 50000000, 29303 / 20000000, 97677 / 50000000, 32559 / 12500000, 347297 / 100000000, 463063 / 100000000, 308709 / 50000000, 102903 / 12500000, 34301 / 3125000, 146351 / 10000000, 1951347 / 100000000],
        B' := 145191 / 200,
        cert := { m := 1451, r := 91 / 100, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 14), .pdd (217 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .pdd (123 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .pdd (11 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (93 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (209 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (487 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (559 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (831 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (191 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (107 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (25 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((12, 4), .pdd (261) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (471) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (725) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (1000) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 4), .pdd (380) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 5), .pdd (686) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 6), .pdd (1050) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 1444000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 27 / 400, 63 / 800, 91 / 1000, 209 / 2000, 3 / 25, 11 / 80],
        ds := [2559 / 10000000, 7679 / 10000000, 10963 / 10000000, 7309 / 5000000, 19491 / 10000000, 25989 / 10000000, 8663 / 2500000, 46203 / 10000000, 12321 / 2000000, 82141 / 10000000, 54761 / 5000000, 14603 / 1000000, 194707 / 10000000],
        B' := 28329 / 40,
        cert := { m := 1416, r := 9 / 20, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (47 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((1, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 13), .pdd (91 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 14), .pdd (489 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_G_i1_r5_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w5_1 chain_19_G_i1_r5 = true := by
  decide +kernel

def chain_19_G_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 7878608400 / 62611,
  Dcell := 54561,
  W_lo := 11 / 4,
  W_hi := 5,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000],
    B' := 172987 / 200,
    cert := { m := 1729, r := 87 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 2173300000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 3 / 340, 33 / 2000, 47 / 2000, 17 / 500, 43 / 1000, 101 / 2000, 53 / 1000, 131 / 2000, 137 / 2000, 41 / 500],
        ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 68439 / 100000000, 91253 / 100000000, 121671 / 100000000, 40557 / 25000000, 13519 / 6250000, 144203 / 50000000, 192271 / 50000000, 512723 / 100000000, 406309 / 50000000],
        B' := 166913 / 200,
        cert := { m := 1669, r := 13 / 100, t := 4 }
      },
      closures := [
        ((4, 13), .pdd (41 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (143 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .pdd (96 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (341 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (501 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .pdd (699 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (62 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (83 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (13 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (191 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (59 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (131 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (35 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (137 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (82 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (667 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (59 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (99 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (963 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (98 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (174 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (159 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (79 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (321 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (21 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (87 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (43) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (8) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (53 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 88880000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 1 / 80, 23 / 1000, 59 / 2000, 43 / 1000, 53 / 1000, 59 / 1000, 131 / 2000, 41 / 500, 41 / 500, 37 / 400],
        ds := [2769 / 100000000, 4787 / 50000000, 50149 / 100000000, 2841 / 3125000, 947 / 781250, 80811 / 50000000, 26937 / 12500000, 8979 / 3125000, 2993 / 781250, 255403 / 50000000, 27243 / 4000000, 9081 / 1000000],
        B' := 160521 / 200,
        cert := { m := 1605, r := 21 / 100, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (189 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (241 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 9 / 10, t := 4 }),
        ((4, 12), .pdd (213 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (73 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (96 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .pdd (489 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (253 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (383 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (111 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (381 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 9), .pdd (139 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (439 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (133 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (963 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (66 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (82 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (144 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (227 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (69 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (199 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (391 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (8) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (141 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (221 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (168 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (911 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (187 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (164 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (517 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (103 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (66 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (271 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (238 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (77 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (397 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (406 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (194 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (142 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (364 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 3074800000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 27 / 400, 63 / 800, 91 / 1000, 209 / 2000, 53 / 500],
        ds := [2769 / 100000000, 26127 / 100000000, 44407 / 50000000, 118419 / 100000000, 157893 / 100000000, 8421 / 4000000, 280701 / 100000000, 93567 / 25000000, 19961 / 4000000, 665367 / 100000000, 221789 / 25000000, 9463 / 800000],
        B' := 153007 / 200,
        cert := { m := 1530, r := 7 / 100, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (7 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 13), .pdd (219 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (271 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (327 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 11), .pdd (301 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (511 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (633 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (33 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (459 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (629 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (209 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (107 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (126 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (379 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (21 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (72 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (96 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (49 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (649 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (109 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (82 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (114 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (156 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (83 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (337 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (133 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (111 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (167 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (93 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (637 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (64 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (126 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (423 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (318 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (177 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 5), .pdd (917 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (231 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (227 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (381 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (115) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 5), .pdd (78 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (196 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (771 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (129) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (41) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (103) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (203) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 58933000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 200, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 27 / 400, 63 / 800, 91 / 1000, 209 / 2000, 3 / 25],
        ds := [2769 / 100000000, 42309 / 50000000, 14103 / 12500000, 4701 / 3125000, 1567 / 781250, 53487 / 20000000, 17829 / 5000000, 5943 / 1250000, 1981 / 312500, 845227 / 100000000, 112697 / 10000000, 1502627 / 100000000],
        B' := 36557 / 50,
        cert := { m := 1462, r := 7 / 25, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (21 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .pdd (119 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .pdd (267 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (333 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (401 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (471 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (271 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (176 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (171 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (103 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (121 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((12, 4), .pdd (172) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (338) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (549) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (789) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 1662800000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 27 / 400, 63 / 800, 91 / 1000, 209 / 2000, 3 / 25],
        ds := [2559 / 10000000, 7679 / 10000000, 11251 / 10000000, 7501 / 5000000, 20003 / 10000000, 26671 / 10000000, 17781 / 5000000, 47417 / 10000000, 63223 / 10000000, 42149 / 5000000, 56199 / 5000000, 29973 / 2000000],
        B' := 142239 / 200,
        cert := { m := 1422, r := 39 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (181 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((1, 17), .pdd (193 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 13), .pdd (87 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 14), .pdd (469 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .dmax { m := 1431, r := 9 / 10, t := 2 }),
        ((2, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_G_i1_r6_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w5_1 chain_19_G_i1_r6 = true := by
  decide +kernel

def chain_19_G_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 66968099200 / 20879,
  Dcell := 927536,
  W_lo := 11 / 4,
  W_hi := 5,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000],
    B' := 84929 / 100,
    cert := { m := 1698, r := 29 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 279350000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 23 / 2000, 19 / 1000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500],
        ds := [2769 / 100000000, 4787 / 50000000, 811 / 2000000, 42697 / 50000000, 113859 / 100000000, 37953 / 25000000, 12651 / 6250000, 269889 / 100000000, 359853 / 100000000, 119951 / 25000000, 486701 / 50000000],
        B' := 158299 / 200,
        cert := { m := 1582, r := 99 / 100, t := 6 }
      },
      closures := [
        ((3, 15), .pdd (101 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .pdd (51 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (141 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (379 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .pdd (123 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (57 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (17 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (299 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .pdd (201 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (223 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (717 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (107 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (151 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (563 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (161 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (24) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (567 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (111 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (197 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (317 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (109 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (979 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (96 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (341 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (139 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (156 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (306 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (327 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (19) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (213 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 636670000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 100, 23 / 1000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 27 / 400, 63 / 800, 91 / 1000, 209 / 2000],
        ds := [2769 / 100000000, 18613 / 50000000, 23421 / 20000000, 156141 / 100000000, 52047 / 25000000, 17349 / 6250000, 370113 / 100000000, 98697 / 20000000, 657981 / 100000000, 877309 / 100000000, 584873 / 50000000],
        B' := 18166 / 25,
        cert := { m := 1453, r := 7 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (37 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .pdd (43 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 12), .pdd (43 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (53 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (319 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (94 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (77 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (103 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (527 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (163 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (196 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (132 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (749 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (64 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (79 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (819 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (121 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (86 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (23) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (147 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (182 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (113 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (177 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (131 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (371 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (248 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (127 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (129 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (231 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (361 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (267 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (379 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (101) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (49 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (439 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (687 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (102) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (144) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 5), .pdd (199 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (441 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (791 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (124) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (183) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 5), .pdd (169 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (749 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (134) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (210) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 690490000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 27 / 400, 63 / 800, 91 / 1000, 209 / 2000],
        ds := [2559 / 10000000, 7679 / 10000000, 577 / 500000, 15387 / 10000000, 20517 / 10000000, 27357 / 10000000, 36477 / 10000000, 12159 / 2500000, 64849 / 10000000, 43233 / 5000000, 14411 / 1250000],
        B' := 139977 / 200,
        cert := { m := 1399, r := 77 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (54 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((1, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 13), .pdd (539 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 14), .pdd (573 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (63 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (68 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (29 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_G_i1_r7_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w5_1 chain_19_G_i1_r7 = true := by
  decide +kernel

def chain_19_G_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 75980724120 / 937,
  Dcell := 15785469,
  W_lo := 11 / 4,
  W_hi := 5,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000],
    B' := 33181 / 40,
    cert := { m := 1659, r := 1 / 20, t := 2 }
  },
  steps := [
    {
      lamPrev := 23475000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 3 / 200, 47 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 13 / 200, 131 / 2000, 41 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 9449 / 12500000, 3667 / 3125000, 156459 / 100000000, 208613 / 100000000, 278151 / 100000000, 370869 / 100000000, 494493 / 100000000, 486701 / 50000000],
        B' := 29823 / 40,
        cert := { m := 1491, r := 3 / 20, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (43 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (21 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (263 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 12), .pdd (293 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (391 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (503 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 10), .pdd (279 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (104 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (583 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (779 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 9), .pdd (201 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (163 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (973 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (68 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (91 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (457 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (831 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (27 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (201 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (141 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (199 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (17 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (31 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (251 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (75 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (61 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (26) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (473 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (767 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (687 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (177 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (377 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (343 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 3410400000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 27 / 400, 63 / 800, 91 / 1000],
        ds := [1439 / 10000000, 8799 / 10000000, 11901 / 10000000, 15869 / 10000000, 21159 / 10000000, 7053 / 2500000, 37617 / 10000000, 50157 / 10000000, 16719 / 2500000, 5573 / 625000],
        B' := 138001 / 200,
        cert := { m := 1380, r := 1 / 100, t := 2 }
      },
      closures := [
        ((1, 17), .pdd (183 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 13), .pdd (71 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 14), .pdd (389 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .pdd (211 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (771 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (173 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (957 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (173 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (99 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (111 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (123 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (36) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (421 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (481 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (54) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (299 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (683 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (165 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (483 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (110) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (124) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (137) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (117) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (147) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (178) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (209) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (239) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (268) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (186) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (238) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (301) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (364) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (426) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (487) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (355) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (453) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (573) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (693) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (811) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 5), .pdd (493) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (639) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (817) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (1030) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (1250) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_i1_r8_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w5_1 chain_19_G_i1_r8 = true := by
  decide +kernel

def chain_19_G_i1_r9 : WIntervalChainRat := {
  r := 9,
  X := 25495440312400 / 11127,
  Dcell := 353122442,
  W_lo := 11 / 4,
  W_hi := 5,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000],
    B' := 807,
    cert := { m := 1614, r := 0, t := 1 }
  },
  steps := [
    {
      lamPrev := 1735800000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 27 / 400, 63 / 800],
        ds := [2769 / 100000000, 26127 / 100000000, 3609 / 3125000, 16859 / 10000000, 224787 / 100000000, 74929 / 25000000, 199811 / 50000000, 53283 / 10000000, 710441 / 100000000],
        B' := 35047 / 50,
        cert := { m := 1401, r := 22 / 25, t := 6 }
      },
      closures := [
        ((2, 16), .pdd (48 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 13), .pdd (123 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (151 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (181 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 11), .pdd (173 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (91 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (144 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (353 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (71 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (131 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (723 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (951 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (12) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (126 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (407 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (12) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (83 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (109 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (138 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (297 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (109 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (88 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (26) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (359 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (471 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (549 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (121 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (111 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (359 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (53) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (366 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (52 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (231 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (423 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (683 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (101) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_i1_r9_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w5_1 chain_19_G_i1_r9 = true := by
  decide +kernel

def chain_19_G_i1_r10 : WIntervalChainRat := {
  r := 10,
  X := 21297554782100 / 163,
  Dcell := 11209239359,
  W_lo := 11 / 4,
  W_hi := 5,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000],
    B' := 78749 / 100,
    cert := { m := 1574, r := 49 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 123950000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 13 / 1000, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 27 / 400],
        ds := [2769 / 100000000, 64823 / 100000000, 126639 / 100000000, 42213 / 25000000, 225137 / 100000000, 300183 / 100000000, 80049 / 20000000, 533661 / 100000000],
        B' := 27311 / 40,
        cert := { m := 1365, r := 11 / 20, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (47 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .pdd (54 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .pdd (123 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (127 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (313 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (15 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (439 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .dmax { m := 1431, r := 9 / 10, t := 2 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (128 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (327 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (161 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (963 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (232 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (62 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (159 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (98 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (117 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (149 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (213 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (143 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (73 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (449 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (537 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (102 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (321 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (46) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (617 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (394 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (969 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (116 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (209 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (328 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (94) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (126) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (161) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_i1_r10_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w5_1 chain_19_G_i1_r10 = true := by
  decide +kernel

def chain_19_G_i1_r11 : WIntervalChainRat := {
  r := 11,
  X := 8410596692451411800 / 4131,
  Dcell := 116490258898219,
  W_lo := 11 / 4,
  W_hi := 5,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000],
    B' := 81771 / 100,
    cert := { m := 1635, r := 21 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 1990000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400],
        ds := [2769 / 100000000, 26127 / 100000000, 3609 / 3125000, 180481 / 100000000, 121317 / 50000000, 323513 / 100000000, 431351 / 100000000],
        B' := 146303 / 200,
        cert := { m := 1463, r := 3 / 100, t := 2 }
      },
      closures := [
        ((2, 16), .pdd (46 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 13), .pdd (233 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (287 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (173 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 11), .pdd (13 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (429 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (109 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (168 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (82 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (122 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (679 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (897 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (57 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (231 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (377 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (56 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (78 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (103 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (131 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (537 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (499 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (163 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (121 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (337 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (89 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 228160000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400],
        ds := [2559 / 10000000, 7679 / 10000000, 12651 / 10000000, 16869 / 10000000, 22493 / 10000000, 29991 / 10000000, 39989 / 10000000],
        B' := 17552 / 25,
        cert := { m := 1404, r := 4 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (263 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((1, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 13), .pdd (689 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 14), .pdd (719 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (169 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (177 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (93 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (41) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (217 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (228 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (477 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_G_i1_r11_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w5_1 chain_19_G_i1_r11 = true := by
  decide +kernel

def chain_19_G_i2_r5 : WIntervalChainRat := {
  r := 5,
  X := 3245390 / 14851,
  Dcell := 899,
  W_lo := 5,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40, 13 / 140],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000, 1198859 / 100000000],
    B' := 42329 / 50,
    cert := { m := 1693, r := 4 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 2987000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 3 / 340, 2 / 125, 47 / 2000, 17 / 500, 43 / 1000, 103 / 2000, 107 / 2000, 131 / 2000, 139 / 2000, 41 / 500, 13 / 140],
        ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 67977 / 100000000, 22659 / 25000000, 120849 / 100000000, 161133 / 100000000, 53711 / 25000000, 286459 / 100000000, 190973 / 50000000, 254631 / 50000000, 679017 / 100000000, 905357 / 100000000],
        B' := 8211 / 10,
        cert := { m := 1642, r := 1 / 5, t := 4 }
      },
      closures := [
        ((4, 13), .pdd (199 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (14 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .pdd (94 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (317 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (233 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .pdd (653 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (64 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (409 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (121 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (889 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (61 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (539 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (431 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (64 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (161 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (163 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (23 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (92 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (197 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (97 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (197 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (174 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (663 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (163 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (331 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (521 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (171 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (211 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (42 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (138 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 204370000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 23 / 2000, 39 / 2000, 57 / 2000, 79 / 2000, 99 / 2000, 109 / 2000, 131 / 2000, 153 / 2000, 41 / 500, 173 / 2000, 53 / 500],
        ds := [2769 / 100000000, 4787 / 50000000, 811 / 2000000, 19887 / 25000000, 6629 / 6250000, 141419 / 100000000, 188559 / 100000000, 62853 / 25000000, 20951 / 6250000, 89391 / 20000000, 29797 / 5000000, 794587 / 100000000, 1501349 / 100000000],
        B' := 15911 / 20,
        cert := { m := 1591, r := 1 / 10, t := 2 }
      },
      closures := [
        ((3, 15), .pdd (11 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .pdd (69 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (54 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (3) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (401 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 11), .pdd (86 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (119 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (33 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .pdd (881 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (71 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (91 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (671 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (929 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (129 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (13 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (291 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (233 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (137 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (19) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (199 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (837 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (15) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (24) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (177 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (186 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (78 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (28) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (224 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (519 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (69 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (289 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (259 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (61 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (162 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (68) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (387 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (297 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (394 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 5), .pdd (931 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 6), .pdd (357 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 13881000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 3 / 200, 53 / 2000, 7 / 200, 6 / 125, 57 / 1000, 131 / 2000, 31 / 400, 41 / 500, 51 / 500, 53 / 500, 53 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 16461 / 25000000, 87793 / 100000000, 58529 / 50000000, 78039 / 50000000, 26013 / 12500000, 277473 / 100000000, 92491 / 25000000, 246643 / 50000000, 131543 / 20000000, 438477 / 50000000, 146159 / 12500000],
        B' := 19576 / 25,
        cert := { m := 1566, r := 2 / 25, t := 2 }
      },
      closures := [
        ((2, 17), .pdd (39 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (49 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (151 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 11), .pdd (229 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (297 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (389 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (247 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 10), .pdd (199 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (541 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (7) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (229 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (161 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (51 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (739 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (13) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (17) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (393 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (703 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (111 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (161 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (219 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (142 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (427 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (153 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (121 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (351 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (477 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (183 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (157 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (281 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (89 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (129 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (181 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (194 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (347 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (110) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 5), .pdd (821 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (117 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (501 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (449 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (197 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (561 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (120) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 3719900000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 125, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 53 / 500, 16 / 125],
        ds := [2769 / 100000000, 22827 / 100000000, 1111 / 1250000, 118507 / 100000000, 15801 / 10000000, 210681 / 100000000, 70227 / 25000000, 23409 / 6250000, 499393 / 100000000, 332929 / 50000000, 887811 / 100000000, 1183749 / 100000000, 1029497 / 50000000],
        B' := 148551 / 200,
        cert := { m := 1485, r := 51 / 100, t := 6 }
      },
      closures := [
        ((2, 16), .pdd (177 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 13), .pdd (21 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (261 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (79 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 11), .pdd (77 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (193 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (123 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (61 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (357 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (493 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (161 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (807 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (103 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (551 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (41 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (113 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (74 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (37 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (118 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (719 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (119 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (177 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (49 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (319 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (40) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (31 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (15) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (124 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (369 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (51) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (333 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 5), .pdd (113 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (139 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (539 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (446 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (133) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 4), .pdd (31 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 5), .pdd (567 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 6), .pdd (139) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 53581000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 3 / 200, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000],
        ds := [3599 / 100000000, 15479 / 20000000, 51597 / 50000000, 137593 / 100000000, 91729 / 50000000, 244611 / 100000000, 326149 / 100000000, 217433 / 50000000, 289911 / 50000000, 96637 / 12500000, 206159 / 20000000, 687197 / 50000000, 916263 / 50000000],
        B' := 71559 / 100,
        cert := { m := 1431, r := 9 / 50, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 14), .pdd (217 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .pdd (123 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .pdd (11 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (93 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (209 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (487 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (559 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (831 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (191 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (107 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (25 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((12, 4), .pdd (295) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (534) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (820) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (1130) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 4), .pdd (438) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 5), .pdd (792) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((13, 6), .pdd (1220) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_i2_r5_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w19_2 chain_19_G_i2_r5 = true := by
  decide +kernel

def chain_19_G_i2_r6 : WIntervalChainRat := {
  r := 6,
  X := 196965210 / 7441,
  Dcell := 54561,
  W_lo := 5,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000],
    B' := 6801 / 8,
    cert := { m := 1700, r := 1 / 4, t := 4 }
  },
  steps := [
    {
      lamPrev := 2173300000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 3 / 340, 33 / 2000, 47 / 2000, 17 / 500, 43 / 1000, 101 / 2000, 53 / 1000, 131 / 2000, 137 / 2000, 41 / 500],
        ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 68439 / 100000000, 91253 / 100000000, 121671 / 100000000, 40557 / 25000000, 13519 / 6250000, 144203 / 50000000, 192271 / 50000000, 512723 / 100000000, 406309 / 50000000],
        B' := 163951 / 200,
        cert := { m := 1639, r := 51 / 100, t := 4 }
      },
      closures := [
        ((4, 13), .pdd (41 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (143 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .pdd (96 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (341 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (501 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .pdd (699 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (62 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (83 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (13 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (191 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (59 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (131 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (35 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (137 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (82 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (667 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (59 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (99 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (963 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (98 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (174 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (159 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (79 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (321 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (21 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (87 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (43) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (8) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (53 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 88880000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 1 / 80, 23 / 1000, 59 / 2000, 43 / 1000, 53 / 1000, 59 / 1000, 131 / 2000, 41 / 500, 41 / 500, 37 / 400],
        ds := [2769 / 100000000, 4787 / 50000000, 50149 / 100000000, 2841 / 3125000, 947 / 781250, 80811 / 50000000, 26937 / 12500000, 8979 / 3125000, 2993 / 781250, 255403 / 50000000, 27243 / 4000000, 9081 / 1000000],
        B' := 157559 / 200,
        cert := { m := 1575, r := 59 / 100, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (189 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (241 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 9 / 10, t := 4 }),
        ((4, 12), .pdd (213 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (73 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (96 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .pdd (489 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (253 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (383 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (111 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (381 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 9), .pdd (139 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (439 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (133 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (963 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (66 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (82 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (144 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (227 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (69 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (199 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (391 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (8) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (141 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (221 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (168 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (911 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (187 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (164 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (517 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (103 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (66 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (271 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (238 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (77 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (397 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (406 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (194 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (142 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (364 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 3074800000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 53 / 500],
        ds := [2769 / 100000000, 26127 / 100000000, 44407 / 50000000, 118419 / 100000000, 157893 / 100000000, 8421 / 4000000, 280701 / 100000000, 93567 / 25000000, 19961 / 4000000, 665367 / 100000000, 221789 / 25000000, 9463 / 800000],
        B' := 30009 / 40,
        cert := { m := 1500, r := 9 / 20, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (7 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 13), .pdd (219 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (271 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (327 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 11), .pdd (301 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (511 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (633 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (33 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (459 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (629 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (209 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (107 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (126 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (379 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (21 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (72 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (96 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (49 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (649 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (109 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (82 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (114 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (156 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (83 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (172 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (27 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (227 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (341 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (95 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (65) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (27 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (53 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (89 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (669 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (931 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 5), .pdd (981 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (247 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (243 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (163 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (123) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 5), .pdd (171 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (43) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (423 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (142) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (41) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (103) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (203) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 58933000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 200, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000],
        ds := [2769 / 100000000, 79751 / 100000000, 21267 / 20000000, 7089 / 5000000, 2363 / 1250000, 126027 / 50000000, 42009 / 12500000, 14003 / 3125000, 298731 / 50000000, 796617 / 100000000, 1062157 / 100000000, 141621 / 10000000],
        B' := 18063 / 25,
        cert := { m := 1445, r := 1 / 25, t := 2 }
      },
      closures := [
        ((2, 14), .pdd (21 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .pdd (119 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .pdd (267 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (333 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (401 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (471 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (271 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (176 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (171 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (103 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (121 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((12, 4), .pdd (195) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 5), .pdd (382) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 6), .pdd (621) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((12, 7), .pdd (894) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 3190200000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000],
        ds := [1439 / 10000000, 1989 / 2500000, 10609 / 10000000, 7073 / 5000000, 9431 / 5000000, 503 / 200000, 16767 / 5000000, 5589 / 1250000, 59617 / 10000000, 7949 / 1000000, 105987 / 10000000, 141317 / 10000000],
        B' := 141419 / 200,
        cert := { m := 1414, r := 19 / 100, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (47 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 13), .pdd (92 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 14), .pdd (201 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .pdd (87 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_G_i2_r6_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w19_2 chain_19_G_i2_r6 = true := by
  decide +kernel

def chain_19_G_i2_r7 : WIntervalChainRat := {
  r := 7,
  X := 13393619840 / 14913,
  Dcell := 927536,
  W_lo := 5,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000],
    B' := 4186 / 5,
    cert := { m := 1674, r := 2 / 5, t := 4 }
  },
  steps := [
    {
      lamPrev := 279350000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 23 / 2000, 19 / 1000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500],
        ds := [2769 / 100000000, 4787 / 50000000, 811 / 2000000, 42697 / 50000000, 113859 / 100000000, 37953 / 25000000, 12651 / 6250000, 269889 / 100000000, 359853 / 100000000, 119951 / 25000000, 486701 / 50000000],
        B' := 3897 / 5,
        cert := { m := 1558, r := 4 / 5, t := 6 }
      },
      closures := [
        ((3, 15), .pdd (101 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .pdd (51 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (141 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (379 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .pdd (123 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (57 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (17 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (299 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .pdd (201 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (223 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (717 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (107 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (151 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (563 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (161 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (24) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (567 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (111 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (197 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (317 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (109 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (979 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (96 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (341 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (139 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (156 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (306 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (327 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (19) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (213 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 636670000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 100, 23 / 1000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500],
        ds := [2769 / 100000000, 18613 / 50000000, 55759 / 50000000, 148691 / 100000000, 39651 / 20000000, 264341 / 100000000, 70491 / 20000000, 469941 / 100000000, 626589 / 100000000, 208863 / 25000000, 69621 / 6250000],
        B' := 71873 / 100,
        cert := { m := 1437, r := 23 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (37 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .pdd (43 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 12), .pdd (43 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (53 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (319 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (94 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (77 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (103 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (527 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (163 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (196 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (132 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (749 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (64 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (79 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (819 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (121 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (86 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (23) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (147 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (182 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (113 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (177 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (131 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (371 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (248 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (127 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (131 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (118 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (369 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (273 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (387 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (104) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (129 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (231 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (723 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (107) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (152) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 5), .pdd (213 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (236 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (847 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (132) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (196) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 5), .pdd (371 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 6), .pdd (411 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 7), .pdd (147) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((11, 8), .pdd (231) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 1072100000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500],
        ds := [2559 / 10000000, 7679 / 10000000, 5491 / 5000000, 14643 / 10000000, 4881 / 2500000, 26033 / 10000000, 34711 / 10000000, 23141 / 5000000, 6171 / 1000000, 2057 / 250000, 109707 / 10000000],
        B' := 69203 / 100,
        cert := { m := 1384, r := 3 / 50, t := 2 }
      },
      closures := [
        ((1, 16), .pdd (17 / 10) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((1, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 13), .pdd (401 / 100) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((2, 14), .pdd (87 / 20) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((2, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (887 / 100) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((3, 12), .pdd (197 / 20) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((3, 13), .pdd (54 / 5) { m := 1437, r := 0, t := 1 } 719 0 0 1),
        ((3, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_G_i2_r7_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w19_2 chain_19_G_i2_r7 = true := by
  decide +kernel

def chain_19_G_i2_r8 : WIntervalChainRat := {
  r := 8,
  X := 759807241200 / 24907,
  Dcell := 15785469,
  W_lo := 5,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000],
    B' := 164047 / 200,
    cert := { m := 1640, r := 47 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 23475000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 3 / 200, 47 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 13 / 200, 131 / 2000, 41 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 9449 / 12500000, 3667 / 3125000, 156459 / 100000000, 208613 / 100000000, 278151 / 100000000, 370869 / 100000000, 494493 / 100000000, 486701 / 50000000],
        B' := 147257 / 200,
        cert := { m := 1472, r := 57 / 100, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (43 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (21 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (263 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 12), .pdd (293 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (391 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (503 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 10), .pdd (279 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (104 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (583 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (779 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 9), .pdd (201 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (163 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (973 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (68 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (91 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (457 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (831 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (27 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (201 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (141 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (199 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (17 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (31 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (251 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (75 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (61 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (26) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (473 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (767 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (687 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (177 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (377 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (343 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 3410400000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000],
        ds := [1439 / 10000000, 8581 / 10000000, 5721 / 5000000, 1907 / 1250000, 10171 / 5000000, 27123 / 10000000, 9041 / 2500000, 48219 / 10000000, 64293 / 10000000, 21431 / 2500000],
        B' := 13679 / 20,
        cert := { m := 1367, r := 9 / 10, t := 6 }
      },
      closures := [
        ((1, 17), .pdd (183 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 13), .pdd (71 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 14), .pdd (389 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .pdd (211 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (771 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (173 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (957 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (173 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (99 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (111 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (123 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (36) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (421 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (481 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (54) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (299 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (683 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (165 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (483 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (110) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (124) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (137) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (117) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (147) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (178) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (209) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (239) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (268) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (190) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (243) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (307) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (372) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (435) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (497) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (373) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (477) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (603) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (729) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (853) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 5), .pdd (527) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 6), .pdd (684) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 7), .pdd (874) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 8), .pdd (1100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((10, 9), .pdd (1340) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_i2_r8_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w19_2 chain_19_G_i2_r8 = true := by
  decide +kernel

def chain_19_G_i2_r9 : WIntervalChainRat := {
  r := 9,
  X := 25495440312400 / 18719,
  Dcell := 353122442,
  W_lo := 5,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000],
    B' := 40103 / 50,
    cert := { m := 1604, r := 3 / 25, t := 2 }
  },
  steps := [
    {
      lamPrev := 1735800000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400],
        ds := [2769 / 100000000, 26127 / 100000000, 3609 / 3125000, 20369 / 12500000, 21727 / 10000000, 144847 / 50000000, 386259 / 100000000, 128753 / 25000000, 686683 / 100000000],
        B' := 139587 / 200,
        cert := { m := 1395, r := 87 / 100, t := 6 }
      },
      closures := [
        ((2, 16), .pdd (48 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 13), .pdd (123 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (151 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (181 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 11), .pdd (173 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (91 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (144 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (353 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (71 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (131 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (723 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (951 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (12) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (126 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (407 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (12) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (83 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (109 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (138 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (297 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (109 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (88 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (26) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (359 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (471 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (28 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (62 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (227 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (367 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (541 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (374 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 6), .pdd (11) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 7), .pdd (243 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 8), .pdd (89 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 9), .pdd (719 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((9, 10), .pdd (106) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_i2_r9_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w19_2 chain_19_G_i2_r9 = true := by
  decide +kernel

def chain_19_G_i2_r10 : WIntervalChainRat := {
  r := 10,
  X := 1618614163439600 / 24327,
  Dcell := 11209239359,
  W_lo := 5,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000],
    B' := 19527 / 25,
    cert := { m := 1562, r := 4 / 25, t := 4 }
  },
  steps := [
    {
      lamPrev := 123950000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 13 / 1000, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000],
        ds := [2769 / 100000000, 64823 / 100000000, 62349 / 50000000, 20783 / 12500000, 110843 / 50000000, 147791 / 50000000, 39411 / 10000000, 525481 / 100000000],
        B' := 135449 / 200,
        cert := { m := 1354, r := 49 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (47 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .pdd (54 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 16), .pdd (123 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (127 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (313 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (15 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (439 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .dmax { m := 1431, r := 9 / 10, t := 2 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (128 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (327 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (161 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (963 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (232 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (62 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (159 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (98 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (117 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (149 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (213 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (143 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (73 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (449 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (537 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (102 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (321 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (46) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (617 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (394 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (969 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 6), .pdd (237 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 7), .pdd (213 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 8), .pdd (67) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 9), .pdd (959 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 10), .pdd (129) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((8, 11), .pdd (164) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    }
  ]
}

theorem chain_19_G_i2_r10_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w19_2 chain_19_G_i2_r10 = true := by
  decide +kernel

def chain_19_G_i2_r11 : WIntervalChainRat := {
  r := 11,
  X := 1051324586556426475 / 1014,
  Dcell := 116490258898219,
  W_lo := 5,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000],
    B' := 8113 / 10,
    cert := { m := 1622, r := 3 / 5, t := 6 }
  },
  steps := [
    {
      lamPrev := 1990000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400],
        ds := [2769 / 100000000, 26127 / 100000000, 3609 / 3125000, 180481 / 100000000, 121317 / 50000000, 323513 / 100000000, 431351 / 100000000],
        B' := 7251 / 10,
        cert := { m := 1450, r := 1 / 5, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (46 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 13), .pdd (233 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .pdd (287 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 15), .pdd (173 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 11), .pdd (13 / 4) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (429 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (109 / 20) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .pdd (168 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((5, 9), .pdd (82 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 10), .pdd (122 / 25) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 11), .pdd (679 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 12), .pdd (897 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 13), .pdd (57 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((5, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((6, 8), .pdd (231 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 9), .pdd (377 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 10), .pdd (56 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 11), .pdd (78 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 12), .pdd (103 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((6, 13), .pdd (131 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 7), .pdd (537 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 8), .pdd (499 / 50) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 9), .pdd (163 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 10), .pdd (121 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 11), .pdd (337 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((7, 12), .pdd (89 / 2) { m := 1442, r := 0, t := 1 } 721 0 0 1)
      ]
    },
    {
      lamPrev := 228160000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400],
        ds := [2559 / 10000000, 7679 / 10000000, 12651 / 10000000, 16869 / 10000000, 22493 / 10000000, 29991 / 10000000, 39989 / 10000000],
        B' := 69567 / 100,
        cert := { m := 1391, r := 17 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (263 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((1, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 13), .pdd (689 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 14), .pdd (719 / 100) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((2, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 11), .pdd (169 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 12), .pdd (177 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 13), .pdd (93 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((3, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1431, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 10), .pdd (41) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 11), .pdd (217 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 12), .pdd (228 / 5) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 13), .pdd (477 / 10) { m := 1442, r := 0, t := 1 } 721 0 0 1),
        ((4, 14), .dmax { m := 1431, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1431, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_G_i2_r11_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_G facsBase19
      B_tgt_nineteen_W_G (some B_mid3_nineteen_W_G) caps_19_w19_2 chain_19_G_i2_r11 = true := by
  decide +kernel

private def Wlo_19_G (iv : Fin 3) : ℚ :=
  match iv.1 with
  | 0 => 1 / 2
  | 1 => 11 / 4
  | _ => 5

private def Whi_19_G (iv : Fin 3) : ℚ :=
  match iv.1 with
  | 0 => 11 / 4
  | 1 => 5
  | _ => 19 / 2

private def capsOf_19_G (iv : Fin 3) : List ℚ :=
  match iv.1 with
  | 0 => caps_19_w11_4
  | 1 => caps_19_w5_1
  | _ => caps_19_w19_2

private def chainOf_19_G (iv : Fin 3) (c : Fin 7) : WIntervalChainRat :=
  match iv.1, c.1 with
  | 0, 0 => chain_19_G_i0_r5
  | 0, 1 => chain_19_G_i0_r6
  | 0, 2 => chain_19_G_i0_r7
  | 0, 3 => chain_19_G_i0_r8
  | 0, 4 => chain_19_G_i0_r9
  | 0, 5 => chain_19_G_i0_r10
  | 0, _ => chain_19_G_i0_r11
  | 1, 0 => chain_19_G_i1_r5
  | 1, 1 => chain_19_G_i1_r6
  | 1, 2 => chain_19_G_i1_r7
  | 1, 3 => chain_19_G_i1_r8
  | 1, 4 => chain_19_G_i1_r9
  | 1, 5 => chain_19_G_i1_r10
  | 1, _ => chain_19_G_i1_r11
  | _, 0 => chain_19_G_i2_r5
  | _, 1 => chain_19_G_i2_r6
  | _, 2 => chain_19_G_i2_r7
  | _, 3 => chain_19_G_i2_r8
  | _, 4 => chain_19_G_i2_r9
  | _, 5 => chain_19_G_i2_r10
  | _, _ => chain_19_G_i2_r11

private def ivList_19_G : List (Fin 3) := List.finRange 3

/-- **Unconditional Multi-Rank `W`-Sliced Track `G` Endpoint for `n = 19` (`k = 20`):**
Parameterized cleanly on `GenumCaps.HasRelationCellCaps 19 GenumCaps.genumCaps19` (Stage 1 `FastGenum` plugs in as a one-liner),
ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_nineteen_multirank_W_G_of_primeDivs
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgenum : GenumCaps.HasRelationCellCaps 19 GenumCaps.genumCaps19)
    (hprime_divs : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_nineteen_W_G.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_nineteen_W_G primes_nineteen_W_G
    716 0 0 1 modulus_nineteen_W_G primes_nineteen_W_G_primeCert_ok
  have hNQ : (∏ q ∈ primes_nineteen_W_G.toFinset, q) = NQ_nineteen_W_G :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_nineteen_W_G_eq.symm)
  have hlog_ge : (B_tgt_nineteen_W_G : ℝ) ≤ Real.log ((232792560 * NQ_nineteen_W_G : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      232792560 * NQ_nineteen_W_G ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_19_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 19) (M := 128)
    (by omega) hprev
    (D := 232792560) (N_Q := NQ_nineteen_W_G) (Q := primes_nineteen_W_G.toFinset) (facs := facsBase19)
    (tab := GcdShiftGen.dmaxTable 19) (Mn := StagedCells.sharpM_19)
    (B_tgt := B_tgt_nineteen_W_G) (B_prior := (some B_mid3_nineteen_W_G))
    (by omega) hpc.2.1 hNQ checkDvdFacs_19_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_nineteen_W_G_m3 hprev hgenum hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_19_ok sharpM_19_bound_staged
    ivList_19_G Wlo_19_G Whi_19_G capsOf_19_G (fun _ => Fin 7) chainOf_19_G
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases h0 : w ≤ (11 / 4 : ℝ)
    · exact ⟨⟨0, by omega⟩, by simp [ivList_19_G], by norm_num [Wlo_19_G]; linarith, by norm_num [Whi_19_G]; linarith⟩
    · push Not at h0
      by_cases h1 : w ≤ (5 : ℝ)
      · exact ⟨⟨1, by omega⟩, by simp [ivList_19_G], by norm_num [Wlo_19_G]; linarith, by norm_num [Whi_19_G]; linarith⟩
      · push Not at h1
        exact ⟨⟨2, by omega⟩, by simp [ivList_19_G], by norm_num [Wlo_19_G]; linarith, by norm_num [Whi_19_G]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk <;> interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
    have hpart := exists_dual_basis_genum_19 hprev hgenum hv
    rcases hpart with ⟨r, a, h, hr_lo, hr_hi, hra, ha_le, hpos_eff, hh_li, hh_vZ, hdet⟩ | ⟨h, hh_li, hh_vZ, hdet⟩
    · interval_cases r
      · exfalso; have hzero := effCapG_19_zero_4 a hra ha_le; omega
      · have hrow : effCapG_19 5 a ≤ 899 := effCapG_19_rowCap_5 a hra ha_le
        have hr_eq : (chainOf_19_G iv ⟨0, by omega⟩).r = 5 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_19_G iv ⟨0, by omega⟩).Dcell = 899 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨0, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 5),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 5) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 5) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 6 a ≤ 54561 := effCapG_19_rowCap_6 a hra ha_le
        have hr_eq : (chainOf_19_G iv ⟨1, by omega⟩).r = 6 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_19_G iv ⟨1, by omega⟩).Dcell = 54561 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨1, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 6),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 6) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 6) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 7 a ≤ 927536 := effCapG_19_rowCap_7 a hra ha_le
        have hr_eq : (chainOf_19_G iv ⟨2, by omega⟩).r = 7 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_19_G iv ⟨2, by omega⟩).Dcell = 927536 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨2, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 7),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 7) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 7) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 8 a ≤ 15785469 := effCapG_19_rowCap_8 a hra ha_le
        have hr_eq : (chainOf_19_G iv ⟨3, by omega⟩).r = 8 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_19_G iv ⟨3, by omega⟩).Dcell = 15785469 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨3, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 8),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 8) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 8) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 9 a ≤ 353122442 := effCapG_19_rowCap_9 a hra ha_le
        have hr_eq : (chainOf_19_G iv ⟨4, by omega⟩).r = 9 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_19_G iv ⟨4, by omega⟩).Dcell = 353122442 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨4, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 9),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 9) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 9) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 10 a ≤ 11209239359 := effCapG_19_rowCap_10 a hra ha_le
        have hr_eq : (chainOf_19_G iv ⟨5, by omega⟩).r = 10 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_19_G iv ⟨5, by omega⟩).Dcell = 11209239359 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨5, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 10),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 10) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 10) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
      · have hrow : effCapG_19 11 a ≤ 116490258898219 := effCapG_19_rowCap_11 a hra ha_le
        have hr_eq : (chainOf_19_G iv ⟨6, by omega⟩).r = 11 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        have hDc_eq : (chainOf_19_G iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
          rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
        refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
          hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
          fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
        rw [hDc_eq]
        have hM : ∀ {r' : ℕ} (heq : r' = 11),
            ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
              (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
            ((Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ)) *
              (Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
          intro r' heq; cases heq; rfl
        rw [hM hr_eq]; exact hdet.trans (by exact_mod_cast hrow)
    · have hr_eq : (chainOf_19_G iv ⟨6, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      have hDc_eq : (chainOf_19_G iv ⟨6, by omega⟩).Dcell = 116490258898219 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk <;> rfl
      refine ⟨⟨6, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = 11),
          ((Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 19) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin 11) (s : Fin 19) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · rw [show chainOf_19_G ⟨0, hiv⟩ ⟨0, hck⟩ = chain_19_G_i0_r5 from rfl]; dsimp only [chain_19_G_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (55229 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨0, hiv⟩ ⟨1, hck⟩ = chain_19_G_i0_r6 from rfl]; dsimp only [chain_19_G_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (44261 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨0, hiv⟩ ⟨2, hck⟩ = chain_19_G_i0_r7 from rfl]; dsimp only [chain_19_G_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (35347 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨0, hiv⟩ ⟨3, hck⟩ = chain_19_G_i0_r8 from rfl]; dsimp only [chain_19_G_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2811 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨0, hiv⟩ ⟨4, hck⟩ = chain_19_G_i0_r9 from rfl]; dsimp only [chain_19_G_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (11127 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨0, hiv⟩ ⟨5, hck⟩ = chain_19_G_i0_r10 from rfl]; dsimp only [chain_19_G_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (1277 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_19_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨0, hiv⟩ ⟨6, hck⟩ = chain_19_G_i0_r11 from rfl]; dsimp only [chain_19_G_i0_r11]
        exact MultiRankShapeCert.schurW (by omega) (1703 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_19_r11_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_19_G ⟨1, hiv⟩ ⟨0, hck⟩ = chain_19_G_i1_r5 from rfl]; dsimp only [chain_19_G_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (46939 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_19_r5_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨1, hiv⟩ ⟨1, hck⟩ = chain_19_G_i1_r6 from rfl]; dsimp only [chain_19_G_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (62611 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_19_r6_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨1, hiv⟩ ⟨2, hck⟩ = chain_19_G_i1_r7 from rfl]; dsimp only [chain_19_G_i1_r7]
        exact MultiRankShapeCert.schurW (by omega) (20879 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_19_r7_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨1, hiv⟩ ⟨3, hck⟩ = chain_19_G_i1_r8 from rfl]; dsimp only [chain_19_G_i1_r8]
        exact MultiRankShapeCert.schurW (by omega) (2811 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨1, hiv⟩ ⟨4, hck⟩ = chain_19_G_i1_r9 from rfl]; dsimp only [chain_19_G_i1_r9]
        exact MultiRankShapeCert.schurW (by omega) (11127 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨1, hiv⟩ ⟨5, hck⟩ = chain_19_G_i1_r10 from rfl]; dsimp only [chain_19_G_i1_r10]
        exact MultiRankShapeCert.schurW (by omega) (3097 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_19_r10_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨1, hiv⟩ ⟨6, hck⟩ = chain_19_G_i1_r11 from rfl]; dsimp only [chain_19_G_i1_r11]
        exact MultiRankShapeCert.schurW (by omega) (4131 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_19_r11_w11_4 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
    · interval_cases ck
      · rw [show chainOf_19_G ⟨2, hiv⟩ ⟨0, hck⟩ = chain_19_G_i2_r5 from rfl]; dsimp only [chain_19_G_i2_r5]
        exact MultiRankShapeCert.directW (by omega) (29702 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_19_r5_w5_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨2, hiv⟩ ⟨1, hck⟩ = chain_19_G_i2_r6 from rfl]; dsimp only [chain_19_G_i2_r6]
        exact MultiRankShapeCert.directW (by omega) (14882 / 5) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_19_r6_w5_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨2, hiv⟩ ⟨2, hck⟩ = chain_19_G_i2_r7 from rfl]; dsimp only [chain_19_G_i2_r7]
        exact MultiRankShapeCert.directW (by omega) (14913 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_19_r7_w5_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨2, hiv⟩ ⟨3, hck⟩ = chain_19_G_i2_r8 from rfl]; dsimp only [chain_19_G_i2_r8]
        exact MultiRankShapeCert.directW (by omega) (74721 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_19_r8_w5_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨2, hiv⟩ ⟨4, hck⟩ = chain_19_G_i2_r9 from rfl]; dsimp only [chain_19_G_i2_r9]
        exact MultiRankShapeCert.directW (by omega) (18719 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.directW_19_r9_w5_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨2, hiv⟩ ⟨5, hck⟩ = chain_19_G_i2_r10 from rfl]; dsimp only [chain_19_G_i2_r10]
        exact MultiRankShapeCert.schurW (by omega) (24327 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_19_r10_w5_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_G ⟨2, hiv⟩ ⟨6, hck⟩ = chain_19_G_i2_r11 from rfl]; dsimp only [chain_19_G_i2_r11]
        exact MultiRankShapeCert.schurW (by omega) (4056 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := SchurShapeWCerts.schurWJensen_19_r11_w5_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    rcases iv with ⟨ivk, hiv⟩
    interval_cases ivk
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_19_w11_4_ok j hj1 hjle R hR0
        (by simpa [capsOf_19_G, caps_19_w11_4] using hRle) (by simpa [capsOf_19_G, caps_19_w11_4] using hcap_ne) s hs
      simpa [Whi_19_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_19_w5_1_ok j hj1 hjle R hR0
        (by simpa [capsOf_19_G, caps_19_w5_1] using hRle) (by simpa [capsOf_19_G, caps_19_w5_1] using hcap_ne) s hs
      simpa [Whi_19_G] using h
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_19_w19_2_ok j hj1 hjle R hR0
        (by simpa [capsOf_19_G, caps_19_w19_2] using hRle) (by simpa [capsOf_19_G, caps_19_w19_2] using hcap_ne) s hs
      simpa [Whi_19_G] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_19_G_i0_r5_ok
      · exact chain_19_G_i0_r6_ok
      · exact chain_19_G_i0_r7_ok
      · exact chain_19_G_i0_r8_ok
      · exact chain_19_G_i0_r9_ok
      · exact chain_19_G_i0_r10_ok
      · exact chain_19_G_i0_r11_ok
    · interval_cases ck
      · exact chain_19_G_i1_r5_ok
      · exact chain_19_G_i1_r6_ok
      · exact chain_19_G_i1_r7_ok
      · exact chain_19_G_i1_r8_ok
      · exact chain_19_G_i1_r9_ok
      · exact chain_19_G_i1_r10_ok
      · exact chain_19_G_i1_r11_ok
    · interval_cases ck
      · exact chain_19_G_i2_r5_ok
      · exact chain_19_G_i2_r6_ok
      · exact chain_19_G_i2_r7_ok
      · exact chain_19_G_i2_r8_ok
      · exact chain_19_G_i2_r9_ok
      · exact chain_19_G_i2_r10_ok
      · exact chain_19_G_i2_r11_ok

end LonelyRunner.TwentyWCerts.TrackG
