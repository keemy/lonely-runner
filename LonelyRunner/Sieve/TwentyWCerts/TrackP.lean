module

public import LonelyRunner.Sieve.FlagDispatch
public import LonelyRunner.Sieve.StagedCells
public import LonelyRunner.Sieve.SchurShapeWCerts19
public import LonelyRunner.Sieve.RelationCaps
public import LonelyRunner.Sieve.Bounds20_21

@[expose] public section

/-!
# Unconditional Multi-Rank `W`-Sliced `k = 20` (`n = 19`) Certificates

Generated deterministically by `scripts/emit_multirank_w_certs.py`.
Targets `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` (M = 128,
exact rational radii `RppAllOKWRat 2` across all `0 ≤ s < j`, ZERO `hcell₁`/`hcell₂`/`hcoloop`).

- **Prime-free unconditional bound:** `Real.log (speedProd v : ℝ) < 874.0000`
- **Track `P` (pure-kernel, zero `GenumCaps`):** `128` primes `[23..797]`, `ln(D · ∏ Q) = 742.4881 > B_tgt = 742.4600` across `1` `W`-intervals.

All proofs use strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`,
zero `sorry`, zero `admit`, and zero `native_decide`.
-/

namespace LonelyRunner.TwentyWCerts.TrackP

open scoped BigOperators Matrix
open LonelyRunner.FlagDispatch
open LonelyRunner.WeightedRounding
open LonelyRunner.SchurShapeW
open LonelyRunner.SchurShapeWCerts
open LonelyRunner.RppWSlice
open LonelyRunner.RelationCaps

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

/-! ## §3  Track `P` (Pure-Kernel, Zero `GenumCaps`, `128` primes, `B_tgt = 742.4600`) -/

def B_tgt_nineteen_W_P : ℚ := 37123 / 50
def primes_nineteen_W_P : List ℕ := [
  23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
  269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
  461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
  571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
  661, 673, 677, 683, 691, 709, 719, 727, 733, 739, 757, 761, 769, 773, 787, 797
]
def NQ_nineteen_W_P : ℕ := 123457584589299093908800509195204891463653053747117331939850513797301761178934922773834718195184712340293007898434053011963929513096832671941671685078795225386772805574732369547305729776128630667197127749943544848686492422130071287925094236513444967477893756909271558715633021925558721065374310786372689806326598543
def modulus_nineteen_W_P : ℕ := 28740007167959484676710077064855286408345941333609036322647567124189198077352878745923285065535628858560400458776683191830793779013365205592941922249006542233563831548124219621783341937253210822311327393556397660800541208368259948098579775559210328398295631078927013888602523194586944107134413166195311574100673070917240080

theorem primes_nineteen_W_P_primeCert_ok :
    StagedCells.checkPrimeCert 232792560 B_tgt_nineteen_W_P primes_nineteen_W_P
      743 8 67 1000 modulus_nineteen_W_P = true := by
  decide +kernel

private theorem mod_nineteen_W_P_eq : 232792560 * NQ_nineteen_W_P = modulus_nineteen_W_P := by
  decide +kernel

def B_mid0_nineteen_W_P : ℚ := 835

def chain_19_P_m0_r0 : WIntervalChainRat := {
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
        Rs := [1 / 380, 3 / 500, 23 / 2000, 3 / 200, 21 / 1000, 57 / 2000, 7 / 200, 43 / 1000, 51 / 1000, 53 / 1000, 131 / 2000, 3 / 40, 13 / 140, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
        ds := [2769 / 100000000, 2907 / 25000000, 8099 / 25000000, 8639 / 20000000, 74587 / 100000000, 1989 / 2000000, 132601 / 100000000, 88401 / 50000000, 29467 / 12500000, 62863 / 20000000, 241347 / 50000000, 80449 / 12500000, 1198859 / 100000000, 399053 / 20000000, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
        B' := 89201 / 100,
        cert := { m := 1784, r := 1 / 50, t := 2 }
      },
      closures := [
        ((2, 17), .dmax { m := 1670, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1670, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1670, r := 0, t := 1 }),
        ((4, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1670, r := 0, t := 1 }),
        ((5, 12), .pdd (6000000) { m := 1821, r := 0, t := 1 } 911 1 2 10),
        ((5, 13), .pdd (2630000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((5, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((6, 11), .pdd (36700000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((6, 12), .pdd (13600000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((6, 13), .pdd (5980000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((7, 10), .pdd (298000000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((7, 11), .pdd (88500000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((7, 12), .pdd (32900000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((8, 9), .pdd (2910000000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((8, 10), .pdd (637000000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((8, 11), .pdd (189000000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((9, 8), .pdd (43600000000) { m := 1821, r := 2 / 5, t := 2 } 911 1 26 100),
        ((9, 9), .pdd (6160000000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((9, 10), .pdd (1350000000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((10, 8), .pdd (132000000000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((10, 9), .pdd (18700000000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((11, 7), .pdd (2790000000000) { m := 1821, r := 0, t := 1 } 911 0 0 1),
        ((11, 8), .pdd (205000000000) { m := 1821, r := 0, t := 1 } 911 0 0 1)
      ]
    },
    {
      lamPrev := 118290000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 7 / 500, 31 / 2000, 47 / 2000, 33 / 1000, 83 / 2000, 23 / 500, 53 / 1000, 131 / 2000, 131 / 2000, 3 / 40, 13 / 140, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
        ds := [2769 / 100000000, 11349 / 50000000, 6053 / 20000000, 20177 / 50000000, 39933 / 50000000, 13311 / 12500000, 4437 / 3125000, 1479 / 781250, 986 / 390625, 67311 / 20000000, 22437 / 5000000, 7479 / 1250000, 1198859 / 100000000, 399053 / 20000000, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
        B' := 22111 / 25,
        cert := { m := 1768, r := 22 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1670, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1670, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1670, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1670, r := 0, t := 1 }),
        ((4, 13), .pdd (351000) { m := 1784, r := 0, t := 1 } 893 1 9 10),
        ((4, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1670, r := 0, t := 1 }),
        ((5, 12), .pdd (1630000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((5, 13), .pdd (784000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((5, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((6, 10), .pdd (23500000) { m := 1784, r := 0, t := 1 } 893 16 61 1000),
        ((6, 11), .pdd (7990000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((6, 12), .pdd (3310000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((6, 13), .pdd (1590000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((7, 9), .pdd (196000000) { m := 1784, r := 0, t := 1 } 893 16 61 1000),
        ((7, 10), .pdd (50700000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((7, 11), .pdd (17300000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((7, 12), .pdd (7160000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((8, 8), .pdd (3000000000) { m := 1784, r := 0, t := 1 } 893 16 61 1000),
        ((8, 9), .pdd (526000000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((8, 10), .pdd (136000000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((8, 11), .pdd (46400000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((9, 8), .pdd (6780000000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((9, 9), .pdd (1190000000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((9, 10), .pdd (309000000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((10, 7), .pdd (113300000000) { m := 1784, r := 0, t := 1 } 893 32 309 10000),
        ((10, 8), .pdd (11100000000) { m := 1784, r := 0, t := 1 } 893 0 0 1),
        ((10, 9), .pdd (1950000000) { m := 1784, r := 0, t := 1 } 893 0 0 1)
      ]
    },
    {
      lamPrev := 53303000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 3 / 200, 37 / 2000, 13 / 500, 7 / 200, 43 / 1000, 21 / 400, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500, 13 / 140, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
        ds := [2769 / 100000000, 26127 / 100000000, 913 / 2000000, 60867 / 100000000, 20289 / 25000000, 108209 / 100000000, 144279 / 100000000, 48093 / 25000000, 256497 / 100000000, 341997 / 100000000, 113999 / 25000000, 742587 / 100000000, 990117 / 100000000, 399053 / 20000000, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
        B' := 87399 / 100,
        cert := { m := 1747, r := 49 / 50, t := 6 }
      },
      closures := [
        ((3, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1670, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1670, r := 0, t := 1 }),
        ((4, 13), .pdd (182000) { m := 1768, r := 4 / 5, t := 2 } 885 1 5 10),
        ((4, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1670, r := 0, t := 1 }),
        ((5, 11), .pdd (2010000) { m := 1768, r := 4 / 5, t := 4 } 885 32 175 10000),
        ((5, 12), .pdd (873000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((5, 13), .pdd (436000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((5, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((6, 10), .pdd (12000000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((6, 11), .pdd (4320000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((6, 12), .pdd (1870000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((6, 13), .pdd (934000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((7, 9), .pdd (97000000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((7, 10), .pdd (26900000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((7, 11), .pdd (9680000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((7, 12), .pdd (4200000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((8, 8), .pdd (1020000000) { m := 1768, r := 4 / 5, t := 2 } 885 2 28 100),
        ((8, 9), .pdd (197000000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((8, 10), .pdd (54500000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((8, 11), .pdd (19600000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((12, 6), .pdd (4590000000000) { m := 1768, r := 0, t := 1 } 885 0 0 1),
        ((12, 7), .pdd (208000000000) { m := 1768, r := 0, t := 1 } 885 0 0 1)
      ]
    },
    {
      lamPrev := 17749000000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 17 / 2000, 3 / 200, 19 / 1000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 63 / 1000, 131 / 2000, 153 / 2000, 41 / 500, 13 / 140, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
        ds := [4899 / 100000000, 23997 / 100000000, 24747 / 50000000, 65993 / 100000000, 22353 / 25000000, 7451 / 6250000, 31791 / 20000000, 211941 / 100000000, 70647 / 25000000, 75357 / 20000000, 25119 / 5000000, 669841 / 100000000, 446561 / 50000000, 399053 / 20000000, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
        B' := 21584 / 25,
        cert := { m := 1726, r := 18 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1670, r := 0, t := 1 }),
        ((4, 13), .pdd (99400) { m := 1747, r := 0, t := 1 } 874 0 0 1),
        ((4, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1670, r := 0, t := 1 }),
        ((5, 11), .pdd (869000) { m := 1747, r := 0, t := 1 } 874 0 0 1),
        ((5, 12), .pdd (401000) { m := 1747, r := 0, t := 1 } 874 0 0 1),
        ((5, 13), .pdd (211000) { m := 1747, r := 0, t := 1 } 874 0 0 1),
        ((5, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((8, 8), .pdd (378000000) { m := 1747, r := 0, t := 1 } 874 0 0 1),
        ((8, 9), .pdd (81900000) { m := 1747, r := 0, t := 1 } 874 0 0 1),
        ((8, 10), .pdd (25000000) { m := 1747, r := 0, t := 1 } 874 0 0 1),
        ((8, 11), .pdd (9680000) { m := 1747, r := 0, t := 1 } 874 0 0 1),
        ((9, 7), .pdd (5700000000) { m := 1747, r := 9 / 10, t := 2 } 874 0 0 1),
        ((9, 8), .pdd (738000000) { m := 1747, r := 0, t := 1 } 874 0 0 1),
        ((9, 9), .pdd (160000000) { m := 1747, r := 0, t := 1 } 874 0 0 1),
        ((9, 10), .pdd (48800000) { m := 1747, r := 0, t := 1 } 874 0 0 1),
        ((11, 6), .pdd (506000000000) { m := 1747, r := 9 / 10, t := 4 } 874 0 0 1),
        ((11, 7), .pdd (28700000000) { m := 1747, r := 0, t := 1 } 874 0 0 1),
        ((11, 8), .pdd (3710000000) { m := 1747, r := 0, t := 1 } 874 0 0 1)
      ]
    },
    {
      lamPrev := 5796100000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 23 / 2000, 3 / 200, 9 / 400, 59 / 2000, 83 / 2000, 99 / 2000, 53 / 1000, 131 / 2000, 137 / 2000, 41 / 500, 41 / 500, 13 / 140, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
        ds := [4899 / 100000000, 36467 / 100000000, 48623 / 100000000, 66807 / 100000000, 22269 / 25000000, 7423 / 6250000, 79179 / 50000000, 26393 / 12500000, 140763 / 50000000, 375369 / 100000000, 500493 / 100000000, 166831 / 25000000, 444883 / 50000000, 399053 / 20000000, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
        B' := 21494 / 25,
        cert := { m := 1719, r := 13 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1670, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1670, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1670, r := 0, t := 1 }),
        ((4, 12), .pdd (79600) { m := 1726, r := 7 / 10, t := 2 } 864 4 16 100),
        ((4, 13), .pdd (44100) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((4, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1670, r := 0, t := 1 }),
        ((5, 10), .pdd (980000) { m := 1726, r := 7 / 10, t := 2 } 864 2 32 100),
        ((5, 11), .pdd (410000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((5, 12), .pdd (201000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((5, 13), .pdd (112000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((5, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((6, 9), .pdd (5460000) { m := 1726, r := 7 / 10, t := 2 } 864 4 16 100),
        ((6, 10), .pdd (1830000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((6, 11), .pdd (767000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((6, 12), .pdd (377000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((6, 13), .pdd (208000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((7, 8), .pdd (50600000) { m := 1726, r := 7 / 10, t := 2 } 864 2 3 10),
        ((7, 9), .pdd (12400000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((7, 10), .pdd (4160000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((7, 11), .pdd (1740000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((7, 12), .pdd (855000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((9, 7), .pdd (1600000000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((9, 8), .pdd (243000000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((9, 9), .pdd (59600000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((9, 10), .pdd (20000000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((10, 6), .pdd (60900000000) { m := 1726, r := 7 / 10, t := 2 } 864 2 32 100),
        ((10, 7), .pdd (4350000000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((10, 8), .pdd (663000000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((10, 9), .pdd (162000000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((11, 6), .pdd (97200000000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((11, 7), .pdd (6940000000) { m := 1726, r := 0, t := 1 } 864 0 0 1),
        ((11, 8), .pdd (1060000000) { m := 1726, r := 0, t := 1 } 864 0 0 1)
      ]
    },
    {
      lamPrev := 3967300000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 250, 23 / 2000, 3 / 200, 47 / 2000, 4 / 125, 43 / 1000, 53 / 1000, 7 / 125, 131 / 2000, 37 / 500, 41 / 500, 41 / 500, 49 / 500, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
        ds := [639 / 10000000, 1791 / 5000000, 597 / 1250000, 879 / 1250000, 9377 / 10000000, 12503 / 10000000, 16671 / 10000000, 22229 / 10000000, 29639 / 10000000, 39519 / 10000000, 52693 / 10000000, 35129 / 5000000, 28797 / 2500000, 40067 / 2500000, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
        B' := 85281 / 100,
        cert := { m := 1705, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1670, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1670, r := 0, t := 1 }),
        ((4, 12), .pdd (60600) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((4, 13), .pdd (34100) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((4, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1670, r := 0, t := 1 }),
        ((5, 10), .pdd (655000) { m := 1719, r := 1 / 2, t := 2 } 860 1 2 10),
        ((5, 11), .pdd (281000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((5, 12), .pdd (141000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((5, 13), .pdd (79600) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((5, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((6, 9), .pdd (3780000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((6, 10), .pdd (1310000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((6, 11), .pdd (563000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((6, 12), .pdd (283000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((6, 13), .pdd (159000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((7, 8), .pdd (30600000) { m := 1719, r := 0, t := 1 } 860 1 2 10),
        ((7, 9), .pdd (7820000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((7, 10), .pdd (2710000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((7, 11), .pdd (1170000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((7, 12), .pdd (585000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((8, 7), .pdd (536000000) { m := 1719, r := 0, t := 1 } 860 1 2 10),
        ((8, 8), .pdd (86500000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((8, 9), .pdd (22100000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((8, 10), .pdd (7660000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((8, 11), .pdd (3290000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((10, 6), .pdd (29100000000) { m := 1719, r := 1 / 2, t := 4 } 860 2 12 100),
        ((10, 7), .pdd (2250000000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((10, 8), .pdd (362000000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((10, 9), .pdd (92500000) { m := 1719, r := 0, t := 1 } 860 0 0 1),
        ((13, 5), .pdd (12000000000000) { m := 1719, r := 1 / 2, t := 4 } 860 2 12 100),
        ((13, 6), .pdd (255000000000) { m := 1719, r := 0, t := 1 } 860 0 0 1)
      ]
    },
    {
      lamPrev := 1908700000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 23 / 2000, 3 / 200, 47 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 13 / 200, 131 / 2000, 41 / 500, 41 / 500, 7 / 80, 53 / 500, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
        ds := [1439 / 10000000, 3239 / 10000000, 4319 / 10000000, 1967 / 2500000, 10491 / 10000000, 13989 / 10000000, 18653 / 10000000, 24871 / 10000000, 16581 / 5000000, 44217 / 10000000, 14739 / 2500000, 78609 / 10000000, 26203 / 2500000, 559 / 40000, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
        B' := 4198 / 5,
        cert := { m := 1679, r := 1 / 5, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1670, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1670, r := 0, t := 1 }),
        ((5, 10), .pdd (339000) { m := 1705, r := 0, t := 1 } 853 0 0 1),
        ((5, 11), .pdd (153000) { m := 1705, r := 0, t := 1 } 853 0 0 1),
        ((5, 12), .pdd (80100) { m := 1705, r := 0, t := 1 } 853 0 0 1),
        ((5, 13), .pdd (46700) { m := 1705, r := 0, t := 1 } 853 0 0 1),
        ((5, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((8, 7), .pdd (166000000) { m := 1705, r := 3 / 5, t := 2 } 853 1 19 100),
        ((8, 8), .pdd (29900000) { m := 1705, r := 0, t := 1 } 853 0 0 1),
        ((8, 9), .pdd (8270000) { m := 1705, r := 0, t := 1 } 853 0 0 1),
        ((8, 10), .pdd (3050000) { m := 1705, r := 0, t := 1 } 853 0 0 1),
        ((8, 11), .pdd (1380000) { m := 1705, r := 0, t := 1 } 853 0 0 1),
        ((10, 6), .pdd (8230000000) { m := 1705, r := 0, t := 1 } 853 0 0 1),
        ((10, 7), .pdd (739000000) { m := 1705, r := 0, t := 1 } 853 0 0 1),
        ((10, 8), .pdd (133000000) { m := 1705, r := 0, t := 1 } 853 0 0 1),
        ((10, 9), .pdd (36700000) { m := 1705, r := 0, t := 1 } 853 0 0 1),
        ((12, 5), .pdd (2150000000000) { m := 1705, r := 3 / 5, t := 2 } 853 1 19 100),
        ((12, 6), .pdd (57200000000) { m := 1705, r := 0, t := 1 } 853 0 0 1),
        ((12, 7), .pdd (5130000000) { m := 1705, r := 0, t := 1 } 853 0 0 1),
        ((13, 5), .pdd (2710000000000) { m := 1705, r := 0, t := 1 } 853 0 0 1),
        ((13, 6), .pdd (72200000000) { m := 1705, r := 0, t := 1 } 853 0 0 1)
      ]
    },
    {
      lamPrev := 475420000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 23 / 2000, 33 / 2000, 57 / 2000, 37 / 1000, 193 / 4000, 113 / 2000, 131 / 2000, 31 / 400, 41 / 500, 89 / 1000, 53 / 500, 53 / 500, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
        ds := [1439 / 10000000, 3849 / 10000000, 5599 / 10000000, 7841 / 10000000, 2091 / 2000000, 697 / 500000, 18587 / 10000000, 24783 / 10000000, 6609 / 2000000, 44061 / 10000000, 14687 / 2500000, 78331 / 10000000, 52221 / 5000000, 17407 / 1250000, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
        B' := 83587 / 100,
        cert := { m := 1671, r := 37 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (4340) { m := 1679, r := 0, t := 1 } 840 1 4 10),
        ((3, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1670, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1670, r := 0, t := 1 }),
        ((4, 11), .pdd (24900) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((4, 12), .pdd (14000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((4, 13), .pdd (8740) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((4, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1670, r := 0, t := 1 }),
        ((5, 9), .pdd (285000) { m := 1679, r := 0, t := 1 } 840 1 4 10),
        ((5, 10), .pdd (119000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((5, 11), .pdd (58900) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((5, 12), .pdd (33300) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((5, 13), .pdd (20700) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((5, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((6, 8), .pdd (1790000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((6, 9), .pdd (577000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((6, 10), .pdd (240000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((6, 11), .pdd (119000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((6, 12), .pdd (67400) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((6, 13), .pdd (41900) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((7, 7), .pdd (18300000) { m := 1679, r := 1 / 5, t := 2 } 840 2 2 10),
        ((7, 8), .pdd (4030000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((7, 9), .pdd (1300000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((7, 10), .pdd (541000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((7, 11), .pdd (269000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((7, 12), .pdd (152000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((8, 7), .pdd (38900000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((8, 8), .pdd (8570000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((8, 9), .pdd (2770000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((8, 10), .pdd (1150000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((8, 11), .pdd (572000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((9, 6), .pdd (599000000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((9, 7), .pdd (71600000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((9, 8), .pdd (15800000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((9, 9), .pdd (5090000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((9, 10), .pdd (2120000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((11, 5), .pdd (79000000000) { m := 1679, r := 0, t := 1 } 840 1 4 10),
        ((11, 6), .pdd (3230000000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((11, 7), .pdd (386000000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((11, 8), .pdd (85100000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((12, 5), .pdd (112000000000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((12, 6), .pdd (4590000000) { m := 1679, r := 0, t := 1 } 840 0 0 1),
        ((12, 7), .pdd (548000000) { m := 1679, r := 0, t := 1 } 840 0 0 1)
      ]
    },
    {
      lamPrev := 320790000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 13 / 1000, 37 / 2000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 131 / 2000, 31 / 400, 41 / 500, 97 / 1000, 53 / 500, 53 / 500, 7 / 60, 3 / 20, 1 / 5, 17 / 60, 9 / 20],
        ds := [1439 / 10000000, 4403 / 10000000, 5871 / 10000000, 1957 / 2500000, 5219 / 5000000, 6959 / 5000000, 9279 / 5000000, 4949 / 2000000, 16497 / 5000000, 5499 / 1250000, 58657 / 10000000, 7821 / 1000000, 2607 / 250000, 869 / 62500, 1111 / 31250, 69993 / 1000000, 32219 / 200000, 12221 / 25000],
        B' := 8343 / 10,
        cert := { m := 1668, r := 3 / 5, t := 4 }
      },
      closures := [
        ((2, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1670, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1670, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1670, r := 0, t := 1 }),
        ((3, 13), .pdd (3140) { m := 1671, r := 7 / 10, t := 2 } 836 1 1 10),
        ((3, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1670, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1670, r := 0, t := 1 }),
        ((5, 9), .pdd (186000) { m := 1671, r := 0, t := 1 } 836 0 0 1),
        ((5, 10), .pdd (79900) { m := 1671, r := 0, t := 1 } 836 0 0 1),
        ((5, 11), .pdd (40800) { m := 1671, r := 0, t := 1 } 836 0 0 1),
        ((5, 12), .pdd (23600) { m := 1671, r := 0, t := 1 } 836 0 0 1),
        ((5, 13), .pdd (14900) { m := 1671, r := 0, t := 1 } 836 0 0 1),
        ((5, 14), .dmax { m := 1670, r := 0, t := 1 }),
        ((7, 7), .pdd (11700000) { m := 1671, r := 0, t := 1 } 836 0 0 1),
        ((7, 8), .pdd (2730000) { m := 1671, r := 0, t := 1 } 836 0 0 1),
        ((7, 9), .pdd (920000) { m := 1671, r := 0, t := 1 } 836 0 0 1),
        ((7, 10), .pdd (396000) { m := 1671, r := 0, t := 1 } 836 0 0 1),
        ((7, 11), .pdd (202000) { m := 1671, r := 0, t := 1 } 836 0 0 1),
        ((7, 12), .pdd (117000) { m := 1671, r := 0, t := 1 } 836 0 0 1),
        ((11, 5), .pdd (31000000000) { m := 1671, r := 7 / 10, t := 2 } 836 1 1 10),
        ((11, 6), .pdd (1430000000) { m := 1671, r := 0, t := 1 } 836 0 0 1),
        ((11, 7), .pdd (185000000) { m := 1671, r := 0, t := 1 } 836 0 0 1),
        ((11, 8), .pdd (43200000) { m := 1671, r := 0, t := 1 } 836 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m0_r0_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid0_nineteen_W_P none caps_19_w19_2 chain_19_P_m0_r0 = true := by
  decide +kernel

private theorem log_speedProd_lt_nineteen_W_P_m0
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_nineteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 19 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid0_nineteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_nineteen_W_P primes_nineteen_W_P
    743 8 67 1000 modulus_nineteen_W_P primes_nineteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_nineteen_W_P.toFinset, q) = NQ_nineteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_nineteen_W_P_eq.symm)
  have hdvd : 232792560 * NQ_nineteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_19_dvd_ce v hv) (hprime_divs v hv hprim)
  exact FlagDispatch.log_lt_of_global_r0_chain_rat (n := 19) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_nineteen_W_P) (Q := primes_nineteen_W_P.toFinset) (facs := facsBase19)
    (tab := GcdShiftGen.dmaxTable 19) (Mn := StagedCells.sharpM_19)
    (B_mid := B_mid0_nineteen_W_P) (H0 := 1971) (B_prior := none)
    (by omega) hpc.2.1 hNQ checkDvdFacs_19_ok hdvd GcdShiftGen.checkDmaxTable_19_ok sharpM_19_bound_staged
    (fun _ h => by cases h) (by norm_num)
    caps_19_w19_2 chain_19_P_m0_r0
    rfl (by norm_num [chain_19_P_m0_r0]) rfl (by norm_num [chain_19_P_m0_r0])
    (fun k₀ hmax => h0_shape_nineteen_1971 v hv k₀ hmax)
    (fun j hj1 hjle R hR0 hRle hcap_ne s hs => by
      simpa [chain_19_P_m0_r0, caps_19_w19_2] using rppAllOKWRat_of_checkRatCapsNat caps_19_w19_2_ok j hj1 hjle R hR0
        (by simpa [caps_19_w19_2] using hRle) (by simpa [caps_19_w19_2] using hcap_ne) s hs)
    chain_19_P_m0_r0_ok

def B_mid1_nineteen_W_P : ℚ := 796

def chain_19_P_m1_i0_r4 : WIntervalChainRat := {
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
        Rs := [1 / 380, 3 / 500, 11 / 1000, 2 / 125, 47 / 2000, 17 / 500, 43 / 1000, 97 / 2000, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500, 13 / 140, 7 / 60],
        ds := [2769 / 100000000, 2907 / 25000000, 8499 / 25000000, 26997 / 50000000, 20713 / 25000000, 11047 / 10000000, 73647 / 50000000, 24549 / 12500000, 261857 / 100000000, 349143 / 100000000, 116381 / 25000000, 742587 / 100000000, 990117 / 100000000, 399053 / 20000000],
        B' := 86189 / 100,
        cert := { m := 1723, r := 39 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 13), .pdd (2920) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((5, 12), .pdd (9340) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 13), .pdd (6830) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((6, 10), .pdd (41700) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 11), .pdd (26100) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 12), .pdd (17800) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 13), .pdd (13000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 9), .pdd (160000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 10), .pdd (88000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 11), .pdd (55000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 12), .pdd (37600) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 8), .pdd (880000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 9), .pdd (404000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 10), .pdd (223000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 11), .pdd (139000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 8), .pdd (2310000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 9), .pdd (1060000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 10), .pdd (584000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 7), .pdd (10900000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 8), .pdd (3780000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 9), .pdd (1730000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 7), .pdd (35200000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 8), .pdd (12200000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((12, 6), .pdd (205000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((12, 7), .pdd (45200000) { m := 1670, r := 0, t := 1 } 835 0 0 1)
      ]
    },
    {
      lamPrev := 1729800000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 400, 23 / 2000, 41 / 2000, 57 / 2000, 39 / 1000, 19 / 400, 53 / 1000, 131 / 2000, 27 / 400, 41 / 500, 41 / 500, 13 / 140, 7 / 60],
        ds := [2769 / 100000000, 19727 / 100000000, 7599 / 25000000, 13509 / 20000000, 4503 / 5000000, 1501 / 1250000, 160107 / 100000000, 213477 / 100000000, 71159 / 25000000, 75903 / 20000000, 506021 / 100000000, 134939 / 20000000, 449797 / 50000000, 399053 / 20000000],
        B' := 21302 / 25,
        cert := { m := 1704, r := 4 / 25, t := 2 }
      },
      closures := [
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 12), .pdd (6120) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((4, 13), .pdd (4220) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((5, 11), .pdd (22600) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 12), .pdd (14400) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 13), .pdd (9940) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((6, 9), .pdd (159000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 10), .pdd (79100) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 11), .pdd (45400) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 12), .pdd (28900) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 13), .pdd (19900) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 8), .pdd (869000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 9), .pdd (351000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 10), .pdd (174000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 11), .pdd (100000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 12), .pdd (63800) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 8), .pdd (2190000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 9), .pdd (883000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 10), .pdd (439000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 11), .pdd (252000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 7), .pdd (12800000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 8), .pdd (3780000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 9), .pdd (1530000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 10), .pdd (758000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 6), .pdd (208000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 7), .pdd (36800000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 8), .pdd (10800000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 9), .pdd (4370000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 6), .pdd (316000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 7), .pdd (55800000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 8), .pdd (16400000) { m := 1670, r := 0, t := 1 } 835 0 0 1)
      ]
    },
    {
      lamPrev := 615870000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 13 / 1000, 47 / 2000, 67 / 2000, 43 / 1000, 53 / 1000, 3 / 50, 131 / 2000, 159 / 2000, 41 / 500, 167 / 2000, 53 / 500, 7 / 60],
        ds := [2769 / 100000000, 26127 / 100000000, 4837 / 12500000, 7363 / 10000000, 49087 / 50000000, 130899 / 100000000, 43633 / 25000000, 23271 / 10000000, 7757 / 2500000, 413707 / 100000000, 55161 / 10000000, 18387 / 2500000, 142247 / 12500000, 758651 / 50000000],
        B' := 84011 / 100,
        cert := { m := 1680, r := 11 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 14), .pdd (1600) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 12), .pdd (6730) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((4, 13), .pdd (4530) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((5, 10), .pdd (41900) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 11), .pdd (23300) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 12), .pdd (14500) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 13), .pdd (9760) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((6, 9), .pdd (190000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 10), .pdd (90800) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 11), .pdd (50500) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 12), .pdd (31400) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 13), .pdd (21100) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 8), .pdd (1020000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 9), .pdd (393000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 10), .pdd (188000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 11), .pdd (105000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 12), .pdd (65000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 7), .pdd (8570000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 8), .pdd (2370000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 9), .pdd (914000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 10), .pdd (437000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 11), .pdd (243000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 6), .pdd (208000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 7), .pdd (33900000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 8), .pdd (9390000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 9), .pdd (3610000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((12, 5), .pdd (24800000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((12, 6), .pdd (1580000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((12, 7), .pdd (257000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((13, 5), .pdd (25700000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((13, 6), .pdd (1640000000) { m := 1670, r := 0, t := 1 } 835 0 0 1)
      ]
    },
    {
      lamPrev := 174700000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 17 / 2000, 3 / 200, 1 / 40, 7 / 200, 43 / 1000, 53 / 1000, 131 / 2000, 141 / 2000, 41 / 500, 41 / 500, 51 / 500, 53 / 500, 7 / 60],
        ds := [4899 / 100000000, 23997 / 100000000, 11809 / 20000000, 78727 / 100000000, 10497 / 10000000, 3499 / 2500000, 93307 / 50000000, 248819 / 100000000, 331759 / 100000000, 221173 / 50000000, 117959 / 20000000, 393197 / 50000000, 524263 / 50000000, 279607 / 20000000],
        B' := 82731 / 100,
        cert := { m := 1654, r := 31 / 50, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 11), .pdd (14500) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((4, 12), .pdd (8750) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((4, 13), .pdd (5740) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((5, 10), .pdd (59000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 11), .pdd (31600) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 12), .pdd (19000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 13), .pdd (12500) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((8, 7), .pdd (12200000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 8), .pdd (3130000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 9), .pdd (1140000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 10), .pdd (520000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 11), .pdd (279000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 6), .pdd (205000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 7), .pdd (30200000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 8), .pdd (7770000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 9), .pdd (2820000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 10), .pdd (1290000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 6), .pdd (375000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 7), .pdd (55300000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 8), .pdd (14200000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 9), .pdd (5160000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((12, 5), .pdd (24700000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((12, 6), .pdd (1370000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((12, 7), .pdd (202000000) { m := 1670, r := 0, t := 1 } 835 0 0 1)
      ]
    },
    {
      lamPrev := 45436000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 9 / 1000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 131 / 2000, 31 / 400, 41 / 500, 51 / 500, 53 / 500, 53 / 500, 7 / 60],
        ds := [4899 / 100000000, 27497 / 100000000, 29503 / 50000000, 3147 / 4000000, 104901 / 100000000, 139869 / 100000000, 186493 / 100000000, 124329 / 50000000, 66309 / 20000000, 22103 / 5000000, 294707 / 50000000, 392943 / 50000000, 130981 / 12500000, 1397131 / 100000000],
        B' := 82609 / 100,
        cert := { m := 1652, r := 9 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 13), .pdd (1550) { m := 1654, r := 3 / 5, t := 2 } 828 2 34 100),
        ((3, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 11), .pdd (8640) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((4, 12), .pdd (5360) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((4, 13), .pdd (3610) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((5, 9), .pdd (67500) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((5, 10), .pdd (32400) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((5, 11), .pdd (18000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((5, 12), .pdd (11200) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((5, 13), .pdd (7550) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((5, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((6, 8), .pdd (400000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((6, 9), .pdd (155000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((6, 10), .pdd (74300) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((6, 11), .pdd (41400) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((6, 12), .pdd (25700) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((6, 13), .pdd (17300) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((7, 7), .pdd (3080000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((7, 8), .pdd (864000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((7, 9), .pdd (334000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((7, 10), .pdd (161000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((7, 11), .pdd (89400) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((7, 12), .pdd (55600) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((9, 6), .pdd (75400000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((9, 7), .pdd (12600000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((9, 8), .pdd (3530000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((9, 9), .pdd (1370000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((9, 10), .pdd (656000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((11, 5), .pdd (3593000000) { m := 1654, r := 31 / 50, t := 4 } 828 64 107 10000),
        ((11, 6), .pdd (241000000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((11, 7), .pdd (40200000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((11, 8), .pdd (11300000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((12, 5), .pdd (8620000000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((12, 6), .pdd (578000000) { m := 1654, r := 0, t := 1 } 828 0 0 1),
        ((12, 7), .pdd (96400000) { m := 1654, r := 0, t := 1 } 828 0 0 1)
      ]
    },
    {
      lamPrev := 39963000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 19 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 131 / 2000, 31 / 400, 41 / 500, 51 / 500, 53 / 500, 53 / 500, 7 / 60],
        ds := [4899 / 100000000, 7799 / 25000000, 29483 / 50000000, 39311 / 50000000, 10483 / 10000000, 69887 / 50000000, 93183 / 50000000, 31061 / 12500000, 165659 / 50000000, 220879 / 50000000, 589011 / 100000000, 785349 / 100000000, 261783 / 25000000, 87261 / 6250000],
        B' := 82497 / 100,
        cert := { m := 1649, r := 47 / 50, t := 6 }
      },
      closures := [
        ((2, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 })
      ]
    },
    {
      lamPrev := 35514000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 1 / 100, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 41 / 500, 51 / 500, 53 / 500, 53 / 500, 7 / 60],
        ds := [4899 / 100000000, 4387 / 12500000, 58923 / 100000000, 15713 / 20000000, 52377 / 50000000, 139673 / 100000000, 186231 / 100000000, 248309 / 100000000, 331079 / 100000000, 441439 / 100000000, 294293 / 50000000, 392391 / 50000000, 130797 / 12500000, 1395169 / 100000000],
        B' := 41197 / 50,
        cert := { m := 1647, r := 22 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((8, 6), .pdd (28400000) { m := 1649, r := 9 / 10, t := 2 } 825 0 0 1),
        ((8, 7), .pdd (4980000) { m := 1649, r := 0, t := 1 } 825 0 0 1),
        ((8, 8), .pdd (1450000) { m := 1649, r := 0, t := 1 } 825 0 0 1),
        ((8, 9), .pdd (577000) { m := 1649, r := 0, t := 1 } 825 0 0 1),
        ((8, 10), .pdd (283000) { m := 1649, r := 0, t := 1 } 825 0 0 1),
        ((8, 11), .pdd (160000) { m := 1649, r := 0, t := 1 } 825 0 0 1)
      ]
    },
    {
      lamPrev := 31843000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 1 / 100, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 33 / 400, 51 / 500, 53 / 500, 53 / 500, 119 / 1000],
        ds := [4899 / 100000000, 4387 / 12500000, 61321 / 100000000, 40881 / 50000000, 109017 / 100000000, 145357 / 100000000, 19381 / 10000000, 129207 / 50000000, 344553 / 100000000, 91881 / 20000000, 612541 / 100000000, 408361 / 50000000, 1088963 / 100000000, 1451951 / 100000000],
        B' := 81939 / 100,
        cert := { m := 1638, r := 39 / 50, t := 4 }
      },
      closures := [
        ((10, 5), .pdd (1570000000) { m := 1647, r := 4 / 5, t := 2 } 824 0 0 1),
        ((10, 6), .pdd (117000000) { m := 1647, r := 0, t := 1 } 824 0 0 1),
        ((10, 7), .pdd (21100000) { m := 1647, r := 0, t := 1 } 824 0 0 1),
        ((10, 8), .pdd (6230000) { m := 1647, r := 0, t := 1 } 824 0 0 1),
        ((10, 9), .pdd (2510000) { m := 1647, r := 0, t := 1 } 824 0 0 1),
        ((14, 4), .pdd (1785000000000) { m := 1647, r := 22 / 25, t := 6 } 824 2 3 100),
        ((14, 5), .pdd (22900000000) { m := 1647, r := 0, t := 1 } 824 0 0 1)
      ]
    },
    {
      lamPrev := 19730000000000000000000000000000000000000,
      nextRow := {
        Rs := [9 / 2000, 23 / 2000, 19 / 1000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 53 / 500, 107 / 1000, 53 / 400],
        ds := [809 / 10000000, 4479 / 10000000, 6651 / 10000000, 8869 / 10000000, 5913 / 5000000, 15769 / 10000000, 10513 / 5000000, 5607 / 2000000, 37381 / 10000000, 24921 / 5000000, 8307 / 1250000, 88609 / 10000000, 59073 / 5000000, 48853 / 2000000],
        B' := 15977 / 20,
        cert := { m := 1597, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 10), .pdd (7520) { m := 1638, r := 0, t := 1 } 820 1 6 10),
        ((4, 11), .pdd (4440) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((4, 12), .pdd (2890) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((4, 13), .pdd (2020) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((10, 5), .pdd (569000000) { m := 1638, r := 0, t := 1 } 820 1 6 10),
        ((10, 6), .pdd (49400000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((10, 7), .pdd (9790000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((10, 8), .pdd (3100000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((10, 9), .pdd (1320000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((13, 4), .pdd (393000000000) { m := 1638, r := 39 / 50, t := 4 } 820 32 19 1000),
        ((13, 5), .pdd (6440000000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((13, 6), .pdd (558000000) { m := 1638, r := 0, t := 1 } 820 0 0 1),
        ((14, 4), .pdd (393000000000) { m := 1638, r := 39 / 50, t := 4 } 820 32 19 1000),
        ((14, 5), .pdd (6450000000) { m := 1638, r := 0, t := 1 } 820 0 0 1)
      ]
    },
    {
      lamPrev := 2271800000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 23 / 2000, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000, 141 / 1000],
        ds := [1439 / 10000000, 3849 / 10000000, 2153 / 2500000, 11483 / 10000000, 15311 / 10000000, 4083 / 2000000, 1361 / 500000, 18147 / 5000000, 6049 / 1250000, 64523 / 10000000, 86031 / 10000000, 28677 / 2500000, 30589 / 2000000, 203927 / 10000000],
        B' := 15391 / 20,
        cert := { m := 1539, r := 1 / 10, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 11), .pdd (454) { m := 1597, r := 0, t := 1 } 799 0 0 1),
        ((3, 12), .pdd (334) { m := 1597, r := 0, t := 1 } 799 0 0 1),
        ((3, 13), .pdd (259) { m := 1597, r := 0, t := 1 } 799 0 0 1),
        ((3, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((12, 4), .pdd (1140000000) { m := 1597, r := 0, t := 1 } 799 0 0 1),
        ((12, 5), .pdd (56800000) { m := 1597, r := 0, t := 1 } 799 0 0 1),
        ((12, 6), .pdd (9600000) { m := 1597, r := 0, t := 1 } 799 0 0 1),
        ((12, 7), .pdd (2970000) { m := 1597, r := 0, t := 1 } 799 0 0 1),
        ((13, 4), .pdd (1690000000) { m := 1597, r := 0, t := 1 } 799 0 0 1),
        ((13, 5), .pdd (84300000) { m := 1597, r := 0, t := 1 } 799 0 0 1),
        ((13, 6), .pdd (14200000) { m := 1597, r := 0, t := 1 } 799 0 0 1),
        ((14, 4), .pdd (3380000000) { m := 1597, r := 0, t := 1 } 799 0 0 1),
        ((14, 5), .pdd (169000000) { m := 1597, r := 0, t := 1 } 799 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m1_i0_r4_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid1_nineteen_W_P (some B_mid0_nineteen_W_P) caps_19_w19_2 chain_19_P_m1_i0_r4 = true := by
  decide +kernel

def chain_19_P_m1_i0_r5 : WIntervalChainRat := {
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
        Rs := [1 / 380, 3 / 500, 23 / 2000, 9 / 500, 1 / 40, 7 / 200, 43 / 1000, 53 / 1000, 53 / 1000, 131 / 2000, 133 / 2000, 41 / 500, 13 / 140],
        ds := [2769 / 100000000, 2907 / 25000000, 1203 / 3125000, 63627 / 100000000, 84837 / 100000000, 113117 / 100000000, 150823 / 100000000, 100549 / 50000000, 268131 / 100000000, 89377 / 25000000, 238339 / 50000000, 719961 / 100000000, 959949 / 100000000],
        B' := 85101 / 100,
        cert := { m := 1702, r := 1 / 50, t := 2 }
      },
      closures := [
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 13), .pdd (3010) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((5, 11), .pdd (14500) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 12), .pdd (9800) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 13), .pdd (7440) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((6, 10), .pdd (47300) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 11), .pdd (29100) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 12), .pdd (19600) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 13), .pdd (14900) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 9), .pdd (197000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 10), .pdd (106000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 11), .pdd (65200) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 12), .pdd (44000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 8), .pdd (867000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 9), .pdd (388000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 10), .pdd (209000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 11), .pdd (129000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 8), .pdd (2920000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 9), .pdd (1310000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 10), .pdd (705000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 7), .pdd (14200000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 8), .pdd (4770000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 9), .pdd (2140000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 6), .pdd (206000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 7), .pdd (43500000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 8), .pdd (14600000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((12, 6), .pdd (280000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((12, 7), .pdd (59100000) { m := 1670, r := 0, t := 1 } 835 0 0 1)
      ]
    },
    {
      lamPrev := 442810000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 7 / 500, 47 / 2000, 33 / 1000, 43 / 1000, 53 / 1000, 119 / 2000, 131 / 2000, 157 / 2000, 41 / 500, 33 / 400, 211 / 2000],
        ds := [2769 / 100000000, 26127 / 100000000, 9899 / 20000000, 71541 / 100000000, 23847 / 25000000, 25437 / 20000000, 8479 / 5000000, 226107 / 100000000, 301477 / 100000000, 40197 / 10000000, 535961 / 100000000, 142923 / 20000000, 1729427 / 100000000],
        B' := 82651 / 100,
        cert := { m := 1653, r := 1 / 50, t := 2 }
      },
      closures := [
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 14), .pdd (1590) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 12), .pdd (6590) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((4, 13), .pdd (4680) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((5, 10), .pdd (41900) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 11), .pdd (23400) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 12), .pdd (14600) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 13), .pdd (10300) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((6, 9), .pdd (184000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 10), .pdd (88500) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 11), .pdd (49400) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 12), .pdd (30700) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 13), .pdd (21800) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 8), .pdd (989000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 9), .pdd (382000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 10), .pdd (183000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 11), .pdd (102000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 12), .pdd (63600) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 7), .pdd (8460000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 8), .pdd (2350000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 9), .pdd (909000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 10), .pdd (436000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 11), .pdd (243000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 7), .pdd (20200000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 8), .pdd (5620000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 9), .pdd (2170000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 10), .pdd (1040000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 6), .pdd (208000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 7), .pdd (34200000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 8), .pdd (9510000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 9), .pdd (3670000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 6), .pdd (536000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 7), .pdd (87900000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 8), .pdd (24500000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((12, 5), .pdd (24800000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((12, 6), .pdd (1590000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((12, 7), .pdd (261000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((13, 5), .pdd (25000000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((13, 6), .pdd (1600000000) { m := 1670, r := 0, t := 1 } 835 0 0 1)
      ]
    },
    {
      lamPrev := 33559000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 1 / 100, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 131 / 2000, 31 / 400, 41 / 500, 201 / 2000, 53 / 500, 53 / 500],
        ds := [4899 / 100000000, 4387 / 12500000, 16367 / 25000000, 87291 / 100000000, 116389 / 100000000, 77593 / 50000000, 41383 / 20000000, 275887 / 100000000, 7357 / 2000000, 490467 / 100000000, 163489 / 25000000, 435971 / 50000000, 116259 / 10000000],
        B' := 40119 / 50,
        cert := { m := 1604, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 13), .pdd (1480) { m := 1653, r := 0, t := 1 } 827 1 4 10),
        ((3, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 11), .pdd (7750) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((4, 12), .pdd (4860) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((4, 13), .pdd (3470) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((5, 9), .pdd (59000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((5, 10), .pdd (28700) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((5, 11), .pdd (16200) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((5, 12), .pdd (10100) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((5, 13), .pdd (7240) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((5, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((6, 8), .pdd (344000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((6, 9), .pdd (135000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((6, 10), .pdd (65900) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((6, 11), .pdd (37200) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((6, 12), .pdd (23300) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((6, 13), .pdd (16600) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((7, 7), .pdd (2580000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((7, 8), .pdd (742000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((7, 9), .pdd (292000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((7, 10), .pdd (142000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((7, 11), .pdd (80200) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((7, 12), .pdd (50300) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((8, 7), .pdd (5740000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((8, 8), .pdd (1650000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((8, 9), .pdd (650000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((8, 10), .pdd (316000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((8, 11), .pdd (178000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((9, 6), .pdd (61200000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((9, 7), .pdd (10600000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((9, 8), .pdd (3030000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((9, 9), .pdd (1200000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((9, 10), .pdd (582000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((10, 6), .pdd (151000000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((10, 7), .pdd (26000000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((10, 8), .pdd (7480000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((10, 9), .pdd (2950000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((11, 5), .pdd (2950000000) { m := 1653, r := 0, t := 1 } 827 8 61 1000),
        ((11, 6), .pdd (207000000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((11, 7), .pdd (35700000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((11, 8), .pdd (10200000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((12, 5), .pdd (6680000000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((12, 6), .pdd (469000000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((12, 7), .pdd (80900000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((13, 5), .pdd (18900000000) { m := 1653, r := 0, t := 1 } 827 0 0 1),
        ((13, 6), .pdd (1330000000) { m := 1653, r := 0, t := 1 } 827 0 0 1)
      ]
    },
    {
      lamPrev := 2649200000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 23 / 2000, 47 / 2000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000],
        ds := [1439 / 10000000, 3849 / 10000000, 10359 / 10000000, 13813 / 10000000, 9209 / 5000000, 12279 / 5000000, 4093 / 1250000, 43659 / 10000000, 58213 / 10000000, 38809 / 5000000, 103491 / 10000000, 137989 / 10000000, 91993 / 5000000],
        B' := 74331 / 100,
        cert := { m := 1486, r := 31 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 12), .pdd (399) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((3, 13), .pdd (321) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((3, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 10), .pdd (2070) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((4, 11), .pdd (1390) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((4, 12), .pdd (1000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((4, 13), .pdd (806) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((8, 6), .pdd (1360000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((8, 7), .pdd (394000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((8, 8), .pdd (165000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((8, 9), .pdd (85800) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((8, 10), .pdd (52000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((8, 11), .pdd (34900) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((10, 5), .pdd (31700000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((10, 6), .pdd (4870000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((10, 7), .pdd (1420000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((10, 8), .pdd (591000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((10, 9), .pdd (308000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((11, 5), .pdd (55100000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((11, 6), .pdd (8480000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((11, 7), .pdd (2470000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((11, 8), .pdd (1030000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((12, 4), .pdd (2090000000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((12, 5), .pdd (89000000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((12, 6), .pdd (13700000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((12, 7), .pdd (3980000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((13, 4), .pdd (3100000000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((13, 5), .pdd (132000000) { m := 1604, r := 0, t := 1 } 803 0 0 1),
        ((13, 6), .pdd (20300000) { m := 1604, r := 0, t := 1 } 803 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m1_i0_r5_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid1_nineteen_W_P (some B_mid0_nineteen_W_P) caps_19_w19_2 chain_19_P_m1_i0_r5 = true := by
  decide +kernel

def chain_19_P_m1_i0_r6 : WIntervalChainRat := {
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
        Rs := [1 / 380, 13 / 2000, 23 / 2000, 19 / 1000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 127 / 2000, 131 / 2000, 157 / 2000, 41 / 500],
        ds := [2769 / 100000000, 883 / 6250000, 8999 / 25000000, 3567 / 5000000, 95121 / 100000000, 31707 / 25000000, 33821 / 20000000, 112737 / 50000000, 300633 / 100000000, 80169 / 20000000, 534461 / 100000000, 142523 / 20000000],
        B' := 20652 / 25,
        cert := { m := 1652, r := 4 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 13), .pdd (4150) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((5, 11), .pdd (17200) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 12), .pdd (11900) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 13), .pdd (8800) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((6, 10), .pdd (70200) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 11), .pdd (43400) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 12), .pdd (30000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 13), .pdd (22200) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 9), .pdd (305000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 10), .pdd (157000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 11), .pdd (97200) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 12), .pdd (67200) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 8), .pdd (1420000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 9), .pdd (601000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 10), .pdd (311000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 11), .pdd (192000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 7), .pdd (8630000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 8), .pdd (2700000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 9), .pdd (1140000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 10), .pdd (591000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 7), .pdd (24900000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 8), .pdd (7810000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 9), .pdd (3310000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 6), .pdd (210000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 7), .pdd (40300000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 8), .pdd (12600000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((12, 6), .pdd (540000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((12, 7), .pdd (104000000) { m := 1670, r := 0, t := 1 } 835 0 0 1)
      ]
    },
    {
      lamPrev := 25726000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 21 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 131 / 2000, 31 / 400, 41 / 500, 49 / 500, 53 / 500],
        ds := [4899 / 100000000, 9799 / 25000000, 1383 / 1562500, 118017 / 100000000, 39339 / 25000000, 13113 / 6250000, 55949 / 20000000, 186497 / 50000000, 248663 / 50000000, 331551 / 50000000, 110517 / 12500000, 36839 / 3125000],
        B' := 37969 / 50,
        cert := { m := 1518, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 13), .pdd (1520) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((3, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 11), .pdd (7420) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((4, 12), .pdd (4950) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((4, 13), .pdd (3550) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((5, 9), .pdd (53200) { m := 1652, r := 0, t := 1 } 827 1 9 10),
        ((5, 10), .pdd (26200) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((5, 11), .pdd (15500) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((5, 12), .pdd (10300) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((5, 13), .pdd (7420) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((5, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((6, 8), .pdd (306000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((6, 9), .pdd (122000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((6, 10), .pdd (60100) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((6, 11), .pdd (35600) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((6, 12), .pdd (23800) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((6, 13), .pdd (17000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((7, 7), .pdd (2260000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((7, 8), .pdd (660000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((7, 9), .pdd (264000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((7, 10), .pdd (130000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((7, 11), .pdd (76900) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((7, 12), .pdd (51300) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((8, 7), .pdd (5020000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((8, 8), .pdd (1470000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((8, 9), .pdd (586000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((8, 10), .pdd (288000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((8, 11), .pdd (171000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((9, 6), .pdd (52300000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((9, 7), .pdd (9230000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((9, 8), .pdd (2700000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((9, 9), .pdd (1080000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((9, 10), .pdd (530000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((10, 6), .pdd (129000000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((10, 7), .pdd (22800000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((10, 8), .pdd (6650000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((10, 9), .pdd (2660000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((11, 5), .pdd (2670000000) { m := 1652, r := 0, t := 1 } 827 8 115 1000),
        ((11, 6), .pdd (194000000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((11, 7), .pdd (34300000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((11, 8), .pdd (10000000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((12, 5), .pdd (5500000000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((12, 6), .pdd (400000000) { m := 1652, r := 0, t := 1 } 827 0 0 1),
        ((12, 7), .pdd (70700000) { m := 1652, r := 0, t := 1 } 827 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m1_i0_r6_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid1_nineteen_W_P (some B_mid0_nineteen_W_P) caps_19_w19_2 chain_19_P_m1_i0_r6 = true := by
  decide +kernel

def chain_19_P_m1_i0_r7 : WIntervalChainRat := {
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
        Rs := [1 / 380, 17 / 2000, 3 / 200, 47 / 2000, 13 / 400, 43 / 1000, 21 / 400, 7 / 125, 131 / 2000, 149 / 2000, 41 / 500],
        ds := [2769 / 100000000, 26127 / 100000000, 61093 / 100000000, 96391 / 100000000, 64261 / 50000000, 171363 / 100000000, 45697 / 20000000, 304647 / 100000000, 406197 / 100000000, 135399 / 25000000, 722129 / 100000000],
        B' := 77443 / 100,
        cert := { m := 1548, r := 43 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 14), .pdd (1620) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 12), .pdd (7290) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((4, 13), .pdd (5160) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((5, 10), .pdd (42300) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 11), .pdd (25200) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 12), .pdd (16500) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 13), .pdd (11700) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((5, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((6, 9), .pdd (168000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 10), .pdd (87000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 11), .pdd (51700) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 12), .pdd (34000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((6, 13), .pdd (24100) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 8), .pdd (874000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 9), .pdd (356000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 10), .pdd (184000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 11), .pdd (110000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((7, 12), .pdd (72000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 7), .pdd (8480000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 8), .pdd (2410000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 9), .pdd (983000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 10), .pdd (508000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((8, 11), .pdd (302000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 7), .pdd (17100000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 8), .pdd (4860000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 9), .pdd (1980000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((9, 10), .pdd (1020000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 6), .pdd (206000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 7), .pdd (34700000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 8), .pdd (9860000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((10, 9), .pdd (4020000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 6), .pdd (441000000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 7), .pdd (74400000) { m := 1670, r := 0, t := 1 } 835 0 0 1),
        ((11, 8), .pdd (21100000) { m := 1670, r := 0, t := 1 } 835 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m1_i0_r7_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid1_nineteen_W_P (some B_mid0_nineteen_W_P) caps_19_w19_2 chain_19_P_m1_i0_r7 = true := by
  decide +kernel

def chain_19_P_m1_i0_r8 : WIntervalChainRat := {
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
        Rs := [7 / 2000, 11 / 1000, 19 / 1000, 57 / 2000, 19 / 500, 193 / 4000, 107 / 2000, 131 / 2000, 153 / 2000, 41 / 500],
        ds := [4899 / 100000000, 8699 / 20000000, 9599 / 10000000, 130679 / 100000000, 174239 / 100000000, 232319 / 100000000, 309759 / 100000000, 413013 / 100000000, 137671 / 25000000, 367123 / 50000000],
        B' := 7219 / 10,
        cert := { m := 1443, r := 4 / 5, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 13), .pdd (2020) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((3, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 11), .pdd (10400) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((4, 12), .pdd (6750) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((4, 13), .pdd (4720) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((5, 9), .pdd (79500) { m := 1659, r := 0, t := 1 } 830 2 235 1000),
        ((5, 10), .pdd (40300) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((5, 11), .pdd (23600) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((5, 12), .pdd (15300) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((5, 13), .pdd (10700) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((5, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((6, 8), .pdd (407000) { m := 1659, r := 0, t := 1 } 830 1 4 10),
        ((6, 9), .pdd (169000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((6, 10), .pdd (85600) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((6, 11), .pdd (50000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((6, 12), .pdd (32400) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((6, 13), .pdd (22600) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((7, 7), .pdd (3450000) { m := 1659, r := 0, t := 1 } 830 1 47 100),
        ((7, 8), .pdd (1050000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((7, 9), .pdd (435000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((7, 10), .pdd (220000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((7, 11), .pdd (129000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((7, 12), .pdd (83400) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((8, 7), .pdd (6420000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((8, 8), .pdd (1950000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((8, 9), .pdd (809000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((8, 10), .pdd (410000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((8, 11), .pdd (240000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((9, 6), .pdd (69900000) { m := 1659, r := 0, t := 1 } 830 1 47 100),
        ((9, 7), .pdd (12300000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((9, 8), .pdd (3750000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((9, 9), .pdd (1550000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((9, 10), .pdd (787000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((10, 6), .pdd (166000000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((10, 7), .pdd (29100000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((10, 8), .pdd (8870000) { m := 1659, r := 0, t := 1 } 830 0 0 1),
        ((10, 9), .pdd (3670000) { m := 1659, r := 0, t := 1 } 830 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m1_i0_r8_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid1_nineteen_W_P (some B_mid0_nineteen_W_P) caps_19_w19_2 chain_19_P_m1_i0_r8 = true := by
  decide +kernel

def chain_19_P_m1_i0_r9 : WIntervalChainRat := {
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
        Rs := [3 / 500, 23 / 2000, 47 / 2000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400],
        ds := [1439 / 10000000, 3849 / 10000000, 6031 / 5000000, 16083 / 10000000, 4289 / 2000000, 14297 / 5000000, 19063 / 5000000, 10167 / 2000000, 67781 / 10000000],
        B' := 68387 / 100,
        cert := { m := 1367, r := 37 / 50, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 12), .pdd (644) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((3, 13), .pdd (501) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((3, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 10), .pdd (3220) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((4, 11), .pdd (2200) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((4, 12), .pdd (1620) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((4, 13), .pdd (1260) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((5, 9), .pdd (12700) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((5, 10), .pdd (7820) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((5, 11), .pdd (5340) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((5, 12), .pdd (3930) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((5, 13), .pdd (3060) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((5, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((6, 8), .pdd (54600) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((6, 9), .pdd (29100) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((6, 10), .pdd (17900) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((6, 11), .pdd (12300) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((6, 12), .pdd (9030) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((6, 13), .pdd (7020) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((7, 7), .pdd (276000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((7, 8), .pdd (118000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((7, 9), .pdd (62800) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((7, 10), .pdd (38700) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((7, 11), .pdd (26500) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((7, 12), .pdd (19500) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((8, 6), .pdd (1940000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((8, 7), .pdd (576000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((8, 8), .pdd (246000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((8, 9), .pdd (131000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((8, 10), .pdd (80800) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((8, 11), .pdd (55200) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((9, 6), .pdd (3800000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((9, 7), .pdd (1130000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((9, 8), .pdd (482000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((9, 9), .pdd (257000) { m := 1614, r := 0, t := 1 } 807 0 0 1),
        ((9, 10), .pdd (158000) { m := 1614, r := 0, t := 1 } 807 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m1_i0_r9_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid1_nineteen_W_P (some B_mid0_nineteen_W_P) caps_19_w19_2 chain_19_P_m1_i0_r9 = true := by
  decide +kernel

def chain_19_P_m1_i0_r10 : WIntervalChainRat := {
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
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000],
        ds := [2559 / 10000000, 7679 / 10000000, 12217 / 10000000, 1629 / 1000000, 21721 / 10000000, 14481 / 5000000, 4827 / 1250000, 51489 / 10000000],
        B' := 67709 / 100,
        cert := { m := 1354, r := 9 / 50, t := 2 }
      },
      closures := [
        ((1, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((1, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 13), .pdd (240) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((2, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 11), .pdd (1200) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((3, 12), .pdd (854) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((3, 13), .pdd (646) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((3, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 10), .pdd (4660) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((4, 11), .pdd (3070) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((4, 12), .pdd (2190) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((4, 13), .pdd (1660) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((5, 9), .pdd (19100) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((5, 10), .pdd (11300) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((5, 11), .pdd (7470) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((5, 12), .pdd (5330) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((5, 13), .pdd (4030) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((5, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((6, 8), .pdd (86400) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((6, 9), .pdd (43900) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((6, 10), .pdd (26000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((6, 11), .pdd (17100) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((6, 12), .pdd (12200) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((6, 13), .pdd (9260) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((7, 7), .pdd (464000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((7, 8), .pdd (187000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((7, 9), .pdd (94700) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((7, 10), .pdd (56100) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((7, 11), .pdd (37000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((7, 12), .pdd (26400) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((8, 6), .pdd (3500000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((8, 7), .pdd (968000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((8, 8), .pdd (389000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((8, 9), .pdd (198000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((8, 10), .pdd (117000) { m := 1605, r := 0, t := 1 } 803 0 0 1),
        ((8, 11), .pdd (77200) { m := 1605, r := 0, t := 1 } 803 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m1_i0_r10_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid1_nineteen_W_P (some B_mid0_nineteen_W_P) caps_19_w19_2 chain_19_P_m1_i0_r10 = true := by
  decide +kernel

def chain_19_P_m1_i0_r11 : WIntervalChainRat := {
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
        Rs := [3 / 500, 23 / 2000, 47 / 2000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400],
        ds := [1439 / 10000000, 3849 / 10000000, 2633 / 2000000, 8777 / 5000000, 11703 / 5000000, 3901 / 1250000, 41611 / 10000000],
        B' := 72723 / 100,
        cert := { m := 1454, r := 23 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 12), .pdd (5680) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((3, 13), .pdd (3670) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((3, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 10), .pdd (46100) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((4, 11), .pdd (24200) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((4, 12), .pdd (14300) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((4, 13), .pdd (9220) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((4, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1592, r := 0, t := 1 }),
        ((5, 9), .pdd (252000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((5, 10), .pdd (112000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((5, 11), .pdd (58700) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((5, 12), .pdd (34700) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((5, 13), .pdd (22400) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((5, 14), .dmax { m := 1592, r := 0, t := 1 }),
        ((6, 8), .pdd (1650000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((6, 9), .pdd (579000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((6, 10), .pdd (257000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((6, 11), .pdd (135000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((6, 12), .pdd (79600) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((6, 13), .pdd (51500) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((7, 7), .pdd (14500000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((7, 8), .pdd (3570000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((7, 9), .pdd (1250000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((7, 10), .pdd (556000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((7, 11), .pdd (291000) { m := 1665, r := 0, t := 1 } 833 0 0 1),
        ((7, 12), .pdd (172000) { m := 1665, r := 0, t := 1 } 833 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m1_i0_r11_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid1_nineteen_W_P (some B_mid0_nineteen_W_P) caps_19_w19_2 chain_19_P_m1_i0_r11 = true := by
  decide +kernel

private def Wlo_19_P_m1 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_19_P_m1 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 19 / 2

private def capsOf_19_P_m1 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_19_w19_2

private def chainOf_19_P_m1 (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_19_P_m1_i0_r4
  | _, 1 => chain_19_P_m1_i0_r5
  | _, 2 => chain_19_P_m1_i0_r6
  | _, 3 => chain_19_P_m1_i0_r7
  | _, 4 => chain_19_P_m1_i0_r8
  | _, 5 => chain_19_P_m1_i0_r9
  | _, 6 => chain_19_P_m1_i0_r10
  | _, _ => chain_19_P_m1_i0_r11

private def ivList_19_P_m1 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_nineteen_W_P_m1
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_nineteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 19 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid1_nineteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_nineteen_W_P primes_nineteen_W_P
    743 8 67 1000 modulus_nineteen_W_P primes_nineteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_nineteen_W_P.toFinset, q) = NQ_nineteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_nineteen_W_P_eq.symm)
  have hdvd : 232792560 * NQ_nineteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_19_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 19) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_nineteen_W_P) (Q := primes_nineteen_W_P.toFinset) (facs := facsBase19)
    (tab := GcdShiftGen.dmaxTable 19) (Mn := StagedCells.sharpM_19)
    (B_mid := B_mid1_nineteen_W_P) (B_prior := (some B_mid0_nineteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_19_ok hdvd GcdShiftGen.checkDmaxTable_19_ok sharpM_19_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_nineteen_W_P_m0 hprev hprime_divs v hv hprim)
    ivList_19_P_m1 Wlo_19_P_m1 Whi_19_P_m1 capsOf_19_P_m1 (fun _ => Fin 8) chainOf_19_P_m1
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_19_P_m1], by norm_num [Wlo_19_P_m1]; linarith, by norm_num [Whi_19_P_m1]; linarith⟩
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
    · have hrcap : scCap19 r a ≤ (chainOf_19_P_m1 iv ⟨r - 4, by omega⟩).Dcell := by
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
      have hr_eq : (chainOf_19_P_m1 iv ⟨r - 4, by omega⟩).r = r := by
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
    · have hr_eq : (chainOf_19_P_m1 iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_19_P_m1 iv ⟨7, by omega⟩).Dcell = 116490258898219 := by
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
      · rw [show chainOf_19_P_m1 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_19_P_m1_i0_r4 from rfl]; dsimp only [chain_19_P_m1_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2747 / 4) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m1 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_19_P_m1_i0_r5 from rfl]; dsimp only [chain_19_P_m1_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (55229 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m1 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_19_P_m1_i0_r6 from rfl]; dsimp only [chain_19_P_m1_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (44261 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m1 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_19_P_m1_i0_r7 from rfl]; dsimp only [chain_19_P_m1_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (35347 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m1 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_19_P_m1_i0_r8 from rfl]; dsimp only [chain_19_P_m1_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2811 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m1 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_19_P_m1_i0_r9 from rfl]; dsimp only [chain_19_P_m1_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (11127 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m1 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_19_P_m1_i0_r10 from rfl]; dsimp only [chain_19_P_m1_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (1277 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_19_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m1 ⟨0, hiv⟩ ⟨7, hck⟩ = chain_19_P_m1_i0_r11 from rfl]; dsimp only [chain_19_P_m1_i0_r11]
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
        (by simpa [capsOf_19_P_m1, caps_19_w19_2] using hRle) (by simpa [capsOf_19_P_m1, caps_19_w19_2] using hcap_ne) s hs
      simpa [Whi_19_P_m1] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_19_P_m1_i0_r4_ok
      · exact chain_19_P_m1_i0_r5_ok
      · exact chain_19_P_m1_i0_r6_ok
      · exact chain_19_P_m1_i0_r7_ok
      · exact chain_19_P_m1_i0_r8_ok
      · exact chain_19_P_m1_i0_r9_ok
      · exact chain_19_P_m1_i0_r10_ok
      · exact chain_19_P_m1_i0_r11_ok

def B_mid2_nineteen_W_P : ℚ := 771

def chain_19_P_m2_i0_r4 : WIntervalChainRat := {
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
        Rs := [1 / 380, 1 / 180, 3 / 340, 17 / 1000, 49 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 27 / 500, 131 / 2000, 69 / 1000, 41 / 500, 13 / 140, 7 / 60],
        ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 67977 / 100000000, 22659 / 25000000, 120849 / 100000000, 161133 / 100000000, 53711 / 25000000, 286459 / 100000000, 190973 / 50000000, 254631 / 50000000, 679017 / 100000000, 905357 / 100000000, 399053 / 20000000],
        B' := 86291 / 100,
        cert := { m := 1725, r := 41 / 50, t := 4 }
      },
      closures := [
        ((4, 13), .pdd (114) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .pdd (112) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 11), .pdd (291) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (278) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (269) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 10), .pdd (599) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 11), .pdd (562) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 12), .pdd (537) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 13), .pdd (519) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 9), .pdd (1470) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 10), .pdd (1340) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 11), .pdd (1260) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 12), .pdd (1200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 8), .pdd (3330) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 9), .pdd (2910) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 10), .pdd (2650) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 11), .pdd (2490) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 7), .pdd (13000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 8), .pdd (10600) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 9), .pdd (9230) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 10), .pdd (8410) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 7), .pdd (22600) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 8), .pdd (18300) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 9), .pdd (16000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 6), .pdd (84500) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 7), .pdd (60000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 8), .pdd (48700) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 6), .pdd (132000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 7), .pdd (94000) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    },
    {
      lamPrev := 1925500000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 23 / 2000, 43 / 2000, 59 / 2000, 21 / 500, 103 / 2000, 111 / 2000, 131 / 2000, 151 / 2000, 41 / 500, 41 / 500, 21 / 200, 7 / 60],
        ds := [2769 / 100000000, 2907 / 25000000, 1203 / 3125000, 3567 / 5000000, 95121 / 100000000, 31707 / 25000000, 33821 / 20000000, 112737 / 50000000, 300633 / 100000000, 80169 / 20000000, 534461 / 100000000, 142523 / 20000000, 1180529 / 100000000, 1574039 / 100000000],
        B' := 16997 / 20,
        cert := { m := 1699, r := 7 / 10, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 15), .pdd (739 / 10) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 12), .pdd (178) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 13), .pdd (162) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .pdd (153) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 10), .pdd (547) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 11), .pdd (473) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (422) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (385) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 9), .pdd (1210) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 10), .pdd (997) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 11), .pdd (862) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 12), .pdd (769) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 13), .pdd (702) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 8), .pdd (3310) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 9), .pdd (2550) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 10), .pdd (2110) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 11), .pdd (1820) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 12), .pdd (1630) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 7), .pdd (12900) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 8), .pdd (8930) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 9), .pdd (6880) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 10), .pdd (5690) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 11), .pdd (4910) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 7), .pdd (25400) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 8), .pdd (17500) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 9), .pdd (13500) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 10), .pdd (11200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 6), .pdd (85600) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 7), .pdd (49200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 8), .pdd (34000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 9), .pdd (26200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 6), .pdd (192000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 7), .pdd (110000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 8), .pdd (76300) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((13, 5), .pdd (1450000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((13, 6), .pdd (587000) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    },
    {
      lamPrev := 487180000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 29 / 2000, 47 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 131 / 2000, 17 / 250, 41 / 500, 41 / 500, 51 / 500, 53 / 500, 7 / 60],
        ds := [2769 / 100000000, 2907 / 25000000, 29601 / 50000000, 78937 / 100000000, 421 / 400000, 70167 / 50000000, 187113 / 100000000, 49897 / 20000000, 332647 / 100000000, 44353 / 10000000, 295687 / 50000000, 788499 / 100000000, 1051333 / 100000000, 700889 / 50000000],
        B' := 83931 / 100,
        cert := { m := 1678, r := 31 / 50, t := 4 }
      },
      closures := [
        ((3, 14), .pdd (811 / 10) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 12), .pdd (230) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 13), .pdd (204) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 10), .pdd (641) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 11), .pdd (531) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (458) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (406) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 9), .pdd (1910) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 10), .pdd (1500) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 11), .pdd (1240) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 12), .pdd (1070) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 13), .pdd (950) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 8), .pdd (5460) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 9), .pdd (3950) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 10), .pdd (3100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 11), .pdd (2570) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 12), .pdd (2220) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 7), .pdd (15600) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 8), .pdd (9940) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 9), .pdd (7190) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 10), .pdd (5650) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 11), .pdd (4680) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 6), .pdd (84000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 7), .pdd (43300) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 8), .pdd (27600) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 9), .pdd (20000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 10), .pdd (15700) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 6), .pdd (137000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 7), .pdd (70700) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 8), .pdd (45100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 9), .pdd (32600) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 5), .pdd (1440000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 6), .pdd (501000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 7), .pdd (258000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((13, 5), .pdd (3460000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((13, 6), .pdd (1200000) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    },
    {
      lamPrev := 160670000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 7 / 1000, 3 / 200, 7 / 250, 71 / 2000, 6 / 125, 111 / 2000, 131 / 2000, 31 / 400, 41 / 500, 189 / 2000, 53 / 500, 53 / 500, 7 / 60],
        ds := [2769 / 100000000, 4207 / 25000000, 29573 / 50000000, 39431 / 50000000, 2103 / 2000000, 701 / 500000, 93467 / 50000000, 124623 / 50000000, 332329 / 100000000, 221553 / 50000000, 73851 / 12500000, 157549 / 20000000, 1050327 / 100000000, 350109 / 25000000],
        B' := 83591 / 100,
        cert := { m := 1671, r := 41 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 14), .pdd (102) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 11), .pdd (292) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 12), .pdd (244) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 13), .pdd (212) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 9), .pdd (1200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 10), .pdd (903) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 11), .pdd (725) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (607) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (526) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 8), .pdd (3320) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 9), .pdd (2280) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 10), .pdd (1720) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 11), .pdd (1380) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 12), .pdd (1160) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 13), .pdd (1000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 7), .pdd (13000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 8), .pdd (7740) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 9), .pdd (5320) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 10), .pdd (4010) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 11), .pdd (3210) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 12), .pdd (2690) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 6), .pdd (103000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 7), .pdd (48600) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 8), .pdd (29000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 9), .pdd (19900) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 10), .pdd (15000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 5), .pdd (1430000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 6), .pdd (441000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 7), .pdd (208000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 8), .pdd (124000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 5), .pdd (2560000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 6), .pdd (788000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 7), .pdd (372000) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    },
    {
      lamPrev := 112300000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 400, 2 / 125, 57 / 2000, 19 / 500, 193 / 4000, 23 / 400, 131 / 2000, 31 / 400, 41 / 500, 201 / 2000, 53 / 500, 53 / 500, 7 / 60],
        ds := [2769 / 100000000, 19727 / 100000000, 29557 / 50000000, 78819 / 100000000, 105093 / 100000000, 1121 / 800000, 93417 / 50000000, 249113 / 100000000, 332151 / 100000000, 442869 / 100000000, 147623 / 25000000, 787323 / 100000000, 209953 / 20000000, 1399687 / 100000000],
        B' := 41723 / 50,
        cert := { m := 1668, r := 23 / 25, t := 6 }
      },
      closures := [
        ((2, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 13), .pdd (116) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 14), .pdd (104) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 11), .pdd (317) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 12), .pdd (263) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 13), .pdd (226) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 9), .pdd (1220) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 10), .pdd (903) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 11), .pdd (717) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (595) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (512) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 8), .pdd (3810) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 9), .pdd (2580) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 10), .pdd (1920) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 11), .pdd (1520) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 12), .pdd (1260) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 13), .pdd (1090) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 7), .pdd (14100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 8), .pdd (8230) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 9), .pdd (5570) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 10), .pdd (4140) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 11), .pdd (3280) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 12), .pdd (2730) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 5), .pdd (1440000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 6), .pdd (424000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 7), .pdd (195000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 8), .pdd (114000) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    },
    {
      lamPrev := 96414000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 125, 17 / 1000, 57 / 2000, 79 / 2000, 193 / 4000, 23 / 400, 131 / 2000, 31 / 400, 41 / 500, 51 / 500, 53 / 500, 53 / 500, 7 / 60],
        ds := [2769 / 100000000, 22827 / 100000000, 1477 / 2500000, 39387 / 50000000, 105033 / 100000000, 28009 / 20000000, 186727 / 100000000, 24897 / 10000000, 331961 / 100000000, 88523 / 20000000, 295077 / 50000000, 786873 / 100000000, 209833 / 20000000, 1398887 / 100000000],
        B' := 41657 / 50,
        cert := { m := 1666, r := 7 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 13), .pdd (113) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 14), .pdd (101) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 9), .pdd (1200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 10), .pdd (888) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 11), .pdd (701) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (580) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (497) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((11, 5), .pdd (1500000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 6), .pdd (436000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 7), .pdd (198000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 8), .pdd (114000) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    },
    {
      lamPrev := 83895000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 125, 7 / 400, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 131 / 2000, 31 / 400, 41 / 500, 51 / 500, 53 / 500, 53 / 500, 119 / 1000],
        ds := [2769 / 100000000, 22827 / 100000000, 61479 / 100000000, 20493 / 25000000, 109297 / 100000000, 14573 / 10000000, 194307 / 100000000, 64769 / 25000000, 69087 / 20000000, 460581 / 100000000, 614109 / 100000000, 818813 / 100000000, 1091751 / 100000000, 1455669 / 100000000],
        B' := 4143 / 5,
        cert := { m := 1657, r := 1 / 5, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (114) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 14), .pdd (101) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 9), .pdd (1250) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 10), .pdd (920) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 11), .pdd (723) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (597) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (510) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((14, 4), .pdd (163000000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((14, 5), .pdd (18100000) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    },
    {
      lamPrev := 52043000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 173 / 2000, 51 / 500, 53 / 500, 53 / 500, 129 / 1000],
        ds := [2769 / 100000000, 26127 / 100000000, 65631 / 100000000, 87509 / 100000000, 116679 / 100000000, 38893 / 25000000, 20743 / 10000000, 138287 / 50000000, 184383 / 50000000, 491689 / 100000000, 327793 / 50000000, 174823 / 20000000, 1165487 / 100000000, 2161783 / 100000000],
        B' := 81673 / 100,
        cert := { m := 1633, r := 23 / 50, t := 4 }
      },
      closures := [
        ((2, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 13), .pdd (118) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 14), .pdd (104) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((8, 6), .pdd (98100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 7), .pdd (42300) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 8), .pdd (23600) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 9), .pdd (15400) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 10), .pdd (11100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 11), .pdd (8640) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 5), .pdd (1450000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 6), .pdd (393000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 7), .pdd (170000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 8), .pdd (94700) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 9), .pdd (61800) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((14, 4), .pdd (163000000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((14, 5), .pdd (16800000) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    },
    {
      lamPrev := 14920000000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 1000, 17 / 2000, 43 / 2000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 53 / 500, 261 / 2000, 141 / 1000],
        ds := [3599 / 100000000, 25297 / 100000000, 86389 / 100000000, 57593 / 50000000, 76791 / 50000000, 204777 / 100000000, 68259 / 25000000, 22753 / 6250000, 242699 / 50000000, 323599 / 50000000, 862931 / 100000000, 46023 / 4000000, 1534101 / 100000000, 2045469 / 100000000],
        B' := 19659 / 25,
        cert := { m := 1572, r := 18 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 12), .pdd (1731 / 10) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 13), .pdd (142) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 14), .pdd (123) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 10), .pdd (672) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 11), .pdd (502) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 12), .pdd (396) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 13), .pdd (326) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((10, 5), .pdd (2980000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 6), .pdd (704000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 7), .pdd (275000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 8), .pdd (143000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 9), .pdd (87900) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((13, 4), .pdd (163000000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((13, 5), .pdd (13700000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((13, 6), .pdd (3230000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((14, 4), .pdd (297000000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((14, 5), .pdd (24900000) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    },
    {
      lamPrev := 609690000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 3 / 200, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000, 613 / 4000],
        ds := [1439 / 10000000, 7559 / 10000000, 10143 / 10000000, 3381 / 2500000, 18033 / 10000000, 4809 / 2000000, 1603 / 500000, 42747 / 10000000, 56997 / 10000000, 18999 / 2500000, 101329 / 10000000, 67553 / 5000000, 90071 / 5000000, 24019 / 1000000],
        B' := 74449 / 100,
        cert := { m := 1488, r := 49 / 50, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 14), .pdd (44) { m := 1572, r := 0, t := 1 } 787 0 0 1),
        ((2, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 11), .pdd (202) { m := 1572, r := 0, t := 1 } 787 0 0 1),
        ((3, 12), .pdd (160) { m := 1572, r := 0, t := 1 } 787 0 0 1),
        ((3, 13), .pdd (132) { m := 1572, r := 0, t := 1 } 787 0 0 1),
        ((3, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((12, 4), .pdd (76100000) { m := 1572, r := 0, t := 1 } 787 0 0 1),
        ((12, 5), .pdd (7470000) { m := 1572, r := 0, t := 1 } 787 0 0 1),
        ((12, 6), .pdd (1890000) { m := 1572, r := 0, t := 1 } 787 0 0 1),
        ((12, 7), .pdd (768000) { m := 1572, r := 0, t := 1 } 787 0 0 1),
        ((13, 4), .pdd (113000000) { m := 1572, r := 0, t := 1 } 787 0 0 1),
        ((13, 5), .pdd (11100000) { m := 1572, r := 0, t := 1 } 787 0 0 1),
        ((13, 6), .pdd (2810000) { m := 1572, r := 0, t := 1 } 787 0 0 1),
        ((14, 3), .pdd (13600000000) { m := 1572, r := 0, t := 1 } 787 1 6 10),
        ((14, 4), .pdd (150000000) { m := 1572, r := 0, t := 1 } 787 0 0 1),
        ((14, 5), .pdd (14800000) { m := 1572, r := 0, t := 1 } 787 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m2_i0_r4_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid2_nineteen_W_P (some B_mid1_nineteen_W_P) caps_19_w19_2 chain_19_P_m2_i0_r4 = true := by
  decide +kernel

def chain_19_P_m2_i0_r5 : WIntervalChainRat := {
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
        Rs := [1 / 380, 1 / 180, 1 / 100, 19 / 1000, 27 / 1000, 7 / 200, 43 / 1000, 53 / 1000, 59 / 1000, 131 / 2000, 149 / 2000, 41 / 500, 13 / 140],
        ds := [2769 / 100000000, 4787 / 50000000, 27651 / 100000000, 67801 / 100000000, 45201 / 50000000, 15067 / 12500000, 32143 / 20000000, 214287 / 100000000, 285717 / 100000000, 380957 / 100000000, 507943 / 100000000, 338629 / 50000000, 903011 / 100000000],
        B' := 42617 / 50,
        cert := { m := 1704, r := 17 / 25, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (581 / 10) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 13), .pdd (118) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .pdd (120) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 11), .pdd (291) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (274) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (275) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 10), .pdd (723) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 11), .pdd (666) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 12), .pdd (627) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 13), .pdd (630) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 9), .pdd (1820) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 10), .pdd (1620) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 11), .pdd (1490) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 12), .pdd (1410) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 8), .pdd (4210) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 9), .pdd (3580) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 10), .pdd (3200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 11), .pdd (2950) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 7), .pdd (12900) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 8), .pdd (10100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 9), .pdd (8600) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 10), .pdd (7680) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 7), .pdd (29600) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 8), .pdd (23200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 9), .pdd (19700) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 6), .pdd (85900) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 7), .pdd (58400) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 8), .pdd (45800) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 6), .pdd (181000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 7), .pdd (123000) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    },
    {
      lamPrev := 509010000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 29 / 2000, 47 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 13 / 200, 131 / 2000, 41 / 500, 41 / 500, 19 / 200, 53 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 16461 / 25000000, 87793 / 100000000, 58529 / 50000000, 78039 / 50000000, 26013 / 12500000, 277473 / 100000000, 92491 / 25000000, 246643 / 50000000, 131543 / 20000000, 438477 / 50000000, 146159 / 12500000],
        B' := 8177 / 10,
        cert := { m := 1635, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 14), .pdd (159 / 2) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 12), .pdd (203) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 13), .pdd (191) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 10), .pdd (551) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 11), .pdd (464) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (404) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (381) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 9), .pdd (1620) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 10), .pdd (1290) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 11), .pdd (1080) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 12), .pdd (946) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 13), .pdd (890) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 8), .pdd (4530) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 9), .pdd (3350) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 10), .pdd (2670) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 11), .pdd (2250) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 12), .pdd (1960) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 7), .pdd (12900) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 8), .pdd (8420) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 9), .pdd (6220) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 10), .pdd (4970) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 11), .pdd (4180) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 7), .pdd (39300) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 8), .pdd (25800) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 9), .pdd (19000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 10), .pdd (15200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 6), .pdd (107000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 7), .pdd (57100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 8), .pdd (37400) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 9), .pdd (27600) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 6), .pdd (321000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 7), .pdd (171000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 8), .pdd (112000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 5), .pdd (1440000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 6), .pdd (526000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 7), .pdd (281000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((13, 5), .pdd (2570000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((13, 6), .pdd (939000) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    },
    {
      lamPrev := 13283000000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 17 / 2000, 39 / 2000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 53 / 500, 31 / 250],
        ds := [4899 / 100000000, 23997 / 100000000, 44407 / 50000000, 118419 / 100000000, 157893 / 100000000, 8421 / 4000000, 280701 / 100000000, 93567 / 25000000, 19961 / 4000000, 665367 / 100000000, 221789 / 25000000, 9463 / 800000, 827917 / 50000000],
        B' := 38683 / 50,
        cert := { m := 1547, r := 8 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 12), .pdd (177) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 13), .pdd (154) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 14), .pdd (138) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 10), .pdd (610) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 11), .pdd (460) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 12), .pdd (366) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 13), .pdd (318) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 9), .pdd (2130) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 10), .pdd (1480) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 11), .pdd (1120) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (888) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (774) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 8), .pdd (7820) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 9), .pdd (4880) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 10), .pdd (3410) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 11), .pdd (2560) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 12), .pdd (2040) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 13), .pdd (1780) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 7), .pdd (32000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 8), .pdd (16900) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 9), .pdd (10500) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 10), .pdd (7350) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 11), .pdd (5540) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 12), .pdd (4400) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 6), .pdd (167000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 7), .pdd (66800) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 8), .pdd (35200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 9), .pdd (22000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 10), .pdd (15300) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 11), .pdd (11500) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 6), .pdd (327000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 7), .pdd (131000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 8), .pdd (69000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 9), .pdd (43100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 10), .pdd (30100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 5), .pdd (2460000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 6), .pdd (600000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 7), .pdd (240000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 8), .pdd (127000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 9), .pdd (79000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 5), .pdd (4280000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 6), .pdd (1040000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 7), .pdd (418000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 8), .pdd (220000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 5), .pdd (10300000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 6), .pdd (2510000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 7), .pdd (1000000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((13, 4), .pdd (162000000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((13, 5), .pdd (14200000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((13, 6), .pdd (3470000) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    },
    {
      lamPrev := 128860000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000],
        ds := [1439 / 10000000, 3863 / 5000000, 5151 / 5000000, 13737 / 10000000, 18317 / 10000000, 24423 / 10000000, 8141 / 2500000, 43419 / 10000000, 14473 / 2500000, 7719 / 1000000, 102921 / 10000000, 137229 / 10000000, 182973 / 10000000],
        B' := 36863 / 50,
        cert := { m := 1474, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 13), .pdd (123 / 5) { m := 1547, r := 0, t := 1 } 774 0 0 1),
        ((2, 14), .pdd (116 / 5) { m := 1547, r := 0, t := 1 } 774 0 0 1),
        ((2, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 11), .pdd (167 / 2) { m := 1547, r := 0, t := 1 } 774 0 0 1),
        ((3, 12), .pdd (358 / 5) { m := 1547, r := 0, t := 1 } 774 0 0 1),
        ((3, 13), .pdd (663 / 10) { m := 1547, r := 0, t := 1 } 774 0 0 1),
        ((3, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((12, 4), .pdd (4150000) { m := 1547, r := 0, t := 1 } 774 0 0 1),
        ((12, 5), .pdd (836000) { m := 1547, r := 0, t := 1 } 774 0 0 1),
        ((12, 6), .pdd (327000) { m := 1547, r := 0, t := 1 } 774 0 0 1),
        ((12, 7), .pdd (177000) { m := 1547, r := 0, t := 1 } 774 0 0 1),
        ((13, 4), .pdd (6160000) { m := 1547, r := 0, t := 1 } 774 0 0 1),
        ((13, 5), .pdd (1240000) { m := 1547, r := 0, t := 1 } 774 0 0 1),
        ((13, 6), .pdd (486000) { m := 1547, r := 0, t := 1 } 774 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m2_i0_r5_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid2_nineteen_W_P (some B_mid1_nineteen_W_P) caps_19_w19_2 chain_19_P_m2_i0_r5 = true := by
  decide +kernel

def chain_19_P_m2_i0_r6 : WIntervalChainRat := {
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
        Rs := [1 / 380, 3 / 500, 23 / 2000, 39 / 2000, 57 / 2000, 71 / 2000, 11 / 250, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500, 41 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 1203 / 3125000, 3567 / 5000000, 95121 / 100000000, 31707 / 25000000, 33821 / 20000000, 112737 / 50000000, 300633 / 100000000, 80169 / 20000000, 534461 / 100000000, 142523 / 20000000],
        B' := 8273 / 10,
        cert := { m := 1654, r := 3 / 5, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 15), .pdd (354 / 5) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 12), .pdd (1733 / 10) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 13), .pdd (169) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .pdd (167) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 11), .pdd (395) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (381) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (373) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 9), .pdd (1220) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 10), .pdd (1040) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 11), .pdd (964) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 12), .pdd (931) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 13), .pdd (910) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 8), .pdd (3300) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 9), .pdd (2660) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 10), .pdd (2270) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 11), .pdd (2110) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 12), .pdd (2030) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 8), .pdd (6890) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 9), .pdd (5550) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 10), .pdd (4740) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 11), .pdd (4390) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 7), .pdd (16300) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 8), .pdd (11900) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 9), .pdd (9580) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 10), .pdd (8190) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 7), .pdd (51900) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 8), .pdd (37900) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 9), .pdd (30500) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 6), .pdd (115000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 7), .pdd (70800) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 8), .pdd (51800) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 6), .pdd (349000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 7), .pdd (216000) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    },
    {
      lamPrev := 29227000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 83 / 1000, 51 / 500, 53 / 500],
        ds := [2769 / 100000000, 26127 / 100000000, 44407 / 50000000, 118419 / 100000000, 157893 / 100000000, 8421 / 4000000, 280701 / 100000000, 93567 / 25000000, 19961 / 4000000, 665367 / 100000000, 221789 / 25000000, 9463 / 800000],
        B' := 76833 / 100,
        cert := { m := 1536, r := 33 / 50, t := 6 }
      },
      closures := [
        ((2, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 13), .pdd (128) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 14), .pdd (117) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 11), .pdd (388) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 12), .pdd (336) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 13), .pdd (300) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 9), .pdd (1370) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 10), .pdd (997) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 11), .pdd (811) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (702) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (627) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 8), .pdd (4760) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 9), .pdd (3140) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 10), .pdd (2290) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 11), .pdd (1860) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 12), .pdd (1610) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 13), .pdd (1440) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 7), .pdd (18200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 8), .pdd (10300) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 9), .pdd (6780) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 10), .pdd (4940) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 11), .pdd (4020) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 12), .pdd (3480) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 6), .pdd (86100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 7), .pdd (37900) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 8), .pdd (21400) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 9), .pdd (14100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 10), .pdd (10300) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 11), .pdd (8390) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 6), .pdd (169000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 7), .pdd (74200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 8), .pdd (42000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 9), .pdd (27700) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 10), .pdd (20200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 5), .pdd (1430000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 6), .pdd (399000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 7), .pdd (175000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 8), .pdd (99300) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 9), .pdd (65500) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 5), .pdd (1930000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 6), .pdd (538000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 7), .pdd (237000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 8), .pdd (134000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 5), .pdd (4640000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 6), .pdd (1290000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((12, 7), .pdd (568000) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m2_i0_r6_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid2_nineteen_W_P (some B_mid1_nineteen_W_P) caps_19_w19_2 chain_19_P_m2_i0_r6 = true := by
  decide +kernel

def chain_19_P_m2_i0_r7 : WIntervalChainRat := {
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
        Rs := [1 / 380, 3 / 500, 3 / 200, 47 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 63 / 1000, 131 / 2000, 41 / 500, 41 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 36191 / 50000000, 9651 / 10000000, 128681 / 100000000, 6863 / 4000000, 228767 / 100000000, 305023 / 100000000, 203349 / 50000000, 108453 / 20000000, 36151 / 5000000],
        B' := 39021 / 50,
        cert := { m := 1560, r := 21 / 25, t := 4 }
      },
      closures := [
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 14), .pdd (87) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 12), .pdd (233) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 13), .pdd (218) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 10), .pdd (568) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 11), .pdd (507) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (465) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (435) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 9), .pdd (1550) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 10), .pdd (1330) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 11), .pdd (1190) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 12), .pdd (1090) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 13), .pdd (1020) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 8), .pdd (4150) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 9), .pdd (3210) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 10), .pdd (2750) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 11), .pdd (2450) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 12), .pdd (2250) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 7), .pdd (12700) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 8), .pdd (8420) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 9), .pdd (6520) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 10), .pdd (5580) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 11), .pdd (4980) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 7), .pdd (35600) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 8), .pdd (23600) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 9), .pdd (18300) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 10), .pdd (15700) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 6), .pdd (95100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 7), .pdd (51600) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 8), .pdd (34200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 9), .pdd (26500) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 6), .pdd (285000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 7), .pdd (155000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((11, 8), .pdd (103000) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    },
    {
      lamPrev := 167870000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500],
        ds := [1439 / 10000000, 8247 / 10000000, 10997 / 10000000, 14663 / 10000000, 19551 / 10000000, 6517 / 2500000, 17379 / 5000000, 9269 / 2000000, 30897 / 5000000, 10299 / 1250000, 3433 / 312500],
        B' := 35519 / 50,
        cert := { m := 1420, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 13), .pdd (39) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((2, 14), .pdd (178 / 5) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((2, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 11), .pdd (135) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((3, 12), .pdd (118) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((3, 13), .pdd (105) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((3, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 10), .pdd (414) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((4, 11), .pdd (347) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((4, 12), .pdd (302) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((4, 13), .pdd (270) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((4, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 9), .pdd (1270) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((5, 10), .pdd (1010) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((5, 11), .pdd (844) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((5, 12), .pdd (734) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((5, 13), .pdd (656) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 8), .pdd (4090) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((6, 9), .pdd (2910) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((6, 10), .pdd (2310) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((6, 11), .pdd (1940) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((6, 12), .pdd (1690) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((6, 13), .pdd (1510) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((7, 7), .pdd (14700) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((7, 8), .pdd (8820) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((7, 9), .pdd (6270) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((7, 10), .pdd (4990) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((7, 11), .pdd (4180) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((7, 12), .pdd (3640) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((8, 6), .pdd (63800) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((8, 7), .pdd (30700) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((8, 8), .pdd (18400) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((8, 9), .pdd (13100) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((8, 10), .pdd (10400) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((8, 11), .pdd (8730) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((9, 6), .pdd (125000) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((9, 7), .pdd (60200) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((9, 8), .pdd (36100) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((9, 9), .pdd (25600) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((9, 10), .pdd (20400) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((10, 5), .pdd (700000) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((10, 6), .pdd (229000) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((10, 7), .pdd (110000) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((10, 8), .pdd (66100) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((10, 9), .pdd (47000) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((11, 5), .pdd (1220000) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((11, 6), .pdd (399000) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((11, 7), .pdd (192000) { m := 1560, r := 0, t := 1 } 781 0 0 1),
        ((11, 8), .pdd (115000) { m := 1560, r := 0, t := 1 } 781 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m2_i0_r7_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid2_nineteen_W_P (some B_mid1_nineteen_W_P) caps_19_w19_2 chain_19_P_m2_i0_r7 = true := by
  decide +kernel

def chain_19_P_m2_i0_r8 : WIntervalChainRat := {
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
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 131 / 2000, 31 / 400, 41 / 500],
        ds := [2769 / 100000000, 26127 / 100000000, 49329 / 50000000, 16443 / 12500000, 5481 / 3125000, 1827 / 781250, 1218 / 390625, 1624 / 390625, 277163 / 50000000, 369551 / 50000000],
        B' := 36573 / 50,
        cert := { m := 1462, r := 23 / 25, t := 6 }
      },
      closures := [
        ((2, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 13), .pdd (133) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 14), .pdd (121) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 11), .pdd (406) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 12), .pdd (350) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 13), .pdd (311) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 9), .pdd (1310) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 10), .pdd (1020) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 11), .pdd (848) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (732) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (650) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 8), .pdd (4180) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 9), .pdd (3000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 10), .pdd (2350) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 11), .pdd (1950) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 12), .pdd (1680) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 13), .pdd (1490) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 7), .pdd (14300) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 8), .pdd (9020) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 9), .pdd (6480) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 10), .pdd (5070) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 11), .pdd (4200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 12), .pdd (3630) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 7), .pdd (31800) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 8), .pdd (20000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 9), .pdd (14400) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 10), .pdd (11300) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 11), .pdd (9340) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 6), .pdd (121000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 7), .pdd (58400) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 8), .pdd (36900) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 9), .pdd (26500) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 10), .pdd (20700) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 6), .pdd (299000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 7), .pdd (144000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 8), .pdd (90900) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((10, 9), .pdd (65400) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m2_i0_r8_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid2_nineteen_W_P (some B_mid1_nineteen_W_P) caps_19_w19_2 chain_19_P_m2_i0_r8 = true := by
  decide +kernel

def chain_19_P_m2_i0_r9 : WIntervalChainRat := {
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
        Rs := [7 / 2000, 3 / 250, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400],
        ds := [4899 / 100000000, 26347 / 50000000, 24079 / 20000000, 160527 / 100000000, 53509 / 25000000, 142691 / 50000000, 38051 / 10000000, 507347 / 100000000, 676463 / 100000000],
        B' := 34563 / 50,
        cert := { m := 1382, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 14), .pdd (791 / 10) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((2, 15), .pdd (703 / 10) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((2, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 11), .pdd (295) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 12), .pdd (239) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 13), .pdd (201) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 10), .pdd (989) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 11), .pdd (758) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 12), .pdd (613) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 13), .pdd (516) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 9), .pdd (3380) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 10), .pdd (2400) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 11), .pdd (1840) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (1490) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (1250) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 8), .pdd (12100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 9), .pdd (7760) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 10), .pdd (5520) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 11), .pdd (4230) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 12), .pdd (3420) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 13), .pdd (2880) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 7), .pdd (48400) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 8), .pdd (26200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 9), .pdd (16700) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 10), .pdd (11900) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 11), .pdd (9130) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 12), .pdd (7390) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 6), .pdd (244000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 7), .pdd (101000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 8), .pdd (54700) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 9), .pdd (34900) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 10), .pdd (24800) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 11), .pdd (19000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 6), .pdd (479000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 7), .pdd (198000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 8), .pdd (107000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 9), .pdd (68500) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((9, 10), .pdd (48700) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m2_i0_r9_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid2_nineteen_W_P (some B_mid1_nineteen_W_P) caps_19_w19_2 chain_19_P_m2_i0_r9 = true := by
  decide +kernel

def chain_19_P_m2_i0_r10 : WIntervalChainRat := {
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
        Rs := [3 / 500, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000],
        ds := [1439 / 10000000, 8799 / 10000000, 12217 / 10000000, 1629 / 1000000, 21721 / 10000000, 14481 / 5000000, 4827 / 1250000, 51489 / 10000000],
        B' := 34063 / 50,
        cert := { m := 1362, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 13), .pdd (144) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((2, 14), .pdd (119) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((2, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 11), .pdd (645) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 12), .pdd (487) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 13), .pdd (387) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 10), .pdd (2340) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 11), .pdd (1660) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 12), .pdd (1250) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 13), .pdd (995) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 9), .pdd (8820) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 10), .pdd (5690) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 11), .pdd (4030) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (3040) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (2420) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 8), .pdd (35800) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 9), .pdd (20200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 10), .pdd (13100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 11), .pdd (9240) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 12), .pdd (6990) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 13), .pdd (5550) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 7), .pdd (167000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 8), .pdd (77200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 9), .pdd (43700) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 10), .pdd (28200) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 11), .pdd (20000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 12), .pdd (15100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 6), .pdd (1030000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 7), .pdd (347000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 8), .pdd (161000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 9), .pdd (91100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 10), .pdd (58800) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((8, 11), .pdd (41600) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m2_i0_r10_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid2_nineteen_W_P (some B_mid1_nineteen_W_P) caps_19_w19_2 chain_19_P_m2_i0_r10 = true := by
  decide +kernel

def chain_19_P_m2_i0_r11 : WIntervalChainRat := {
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
        Rs := [7 / 2000, 23 / 2000, 47 / 2000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400],
        ds := [4899 / 100000000, 9599 / 20000000, 6583 / 5000000, 175547 / 100000000, 234063 / 100000000, 62417 / 20000000, 208057 / 50000000],
        B' := 18384 / 25,
        cert := { m := 1470, r := 18 / 25, t := 6 }
      },
      closures := [
        ((1, 18), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 15), .pdd (346 / 5) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((2, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 12), .pdd (230) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 13), .pdd (195) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 14), .pdd (170) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((3, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 10), .pdd (922) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 11), .pdd (711) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 12), .pdd (578) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 13), .pdd (489) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((4, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1542, r := 0, t := 1 }),
        ((5, 9), .pdd (3130) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 10), .pdd (2240) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 11), .pdd (1730) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 12), .pdd (1410) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 13), .pdd (1190) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((5, 14), .dmax { m := 1542, r := 0, t := 1 }),
        ((6, 8), .pdd (11100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 9), .pdd (7180) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 10), .pdd (5150) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 11), .pdd (3970) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 12), .pdd (3230) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((6, 13), .pdd (2730) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 7), .pdd (43800) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 8), .pdd (24000) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 9), .pdd (15500) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 10), .pdd (11100) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 11), .pdd (8570) { m := 1592, r := 0, t := 1 } 796 0 0 1),
        ((7, 12), .pdd (6970) { m := 1592, r := 0, t := 1 } 796 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m2_i0_r11_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid2_nineteen_W_P (some B_mid1_nineteen_W_P) caps_19_w19_2 chain_19_P_m2_i0_r11 = true := by
  decide +kernel

private def Wlo_19_P_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_19_P_m2 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 19 / 2

private def capsOf_19_P_m2 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_19_w19_2

private def chainOf_19_P_m2 (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_19_P_m2_i0_r4
  | _, 1 => chain_19_P_m2_i0_r5
  | _, 2 => chain_19_P_m2_i0_r6
  | _, 3 => chain_19_P_m2_i0_r7
  | _, 4 => chain_19_P_m2_i0_r8
  | _, 5 => chain_19_P_m2_i0_r9
  | _, 6 => chain_19_P_m2_i0_r10
  | _, _ => chain_19_P_m2_i0_r11

private def ivList_19_P_m2 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_nineteen_W_P_m2
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_nineteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 19 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid2_nineteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_nineteen_W_P primes_nineteen_W_P
    743 8 67 1000 modulus_nineteen_W_P primes_nineteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_nineteen_W_P.toFinset, q) = NQ_nineteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_nineteen_W_P_eq.symm)
  have hdvd : 232792560 * NQ_nineteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_19_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 19) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_nineteen_W_P) (Q := primes_nineteen_W_P.toFinset) (facs := facsBase19)
    (tab := GcdShiftGen.dmaxTable 19) (Mn := StagedCells.sharpM_19)
    (B_mid := B_mid2_nineteen_W_P) (B_prior := (some B_mid1_nineteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_19_ok hdvd GcdShiftGen.checkDmaxTable_19_ok sharpM_19_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_nineteen_W_P_m1 hprev hprime_divs v hv hprim)
    ivList_19_P_m2 Wlo_19_P_m2 Whi_19_P_m2 capsOf_19_P_m2 (fun _ => Fin 8) chainOf_19_P_m2
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_19_P_m2], by norm_num [Wlo_19_P_m2]; linarith, by norm_num [Whi_19_P_m2]; linarith⟩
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
    · have hrcap : scCap19 r a ≤ (chainOf_19_P_m2 iv ⟨r - 4, by omega⟩).Dcell := by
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
      have hr_eq : (chainOf_19_P_m2 iv ⟨r - 4, by omega⟩).r = r := by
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
    · have hr_eq : (chainOf_19_P_m2 iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_19_P_m2 iv ⟨7, by omega⟩).Dcell = 116490258898219 := by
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
      · rw [show chainOf_19_P_m2 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_19_P_m2_i0_r4 from rfl]; dsimp only [chain_19_P_m2_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2747 / 4) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m2 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_19_P_m2_i0_r5 from rfl]; dsimp only [chain_19_P_m2_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (55229 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m2 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_19_P_m2_i0_r6 from rfl]; dsimp only [chain_19_P_m2_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (44261 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m2 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_19_P_m2_i0_r7 from rfl]; dsimp only [chain_19_P_m2_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (35347 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m2 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_19_P_m2_i0_r8 from rfl]; dsimp only [chain_19_P_m2_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2811 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m2 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_19_P_m2_i0_r9 from rfl]; dsimp only [chain_19_P_m2_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (11127 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m2 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_19_P_m2_i0_r10 from rfl]; dsimp only [chain_19_P_m2_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (1277 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_19_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m2 ⟨0, hiv⟩ ⟨7, hck⟩ = chain_19_P_m2_i0_r11 from rfl]; dsimp only [chain_19_P_m2_i0_r11]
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
        (by simpa [capsOf_19_P_m2, caps_19_w19_2] using hRle) (by simpa [capsOf_19_P_m2, caps_19_w19_2] using hcap_ne) s hs
      simpa [Whi_19_P_m2] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_19_P_m2_i0_r4_ok
      · exact chain_19_P_m2_i0_r5_ok
      · exact chain_19_P_m2_i0_r6_ok
      · exact chain_19_P_m2_i0_r7_ok
      · exact chain_19_P_m2_i0_r8_ok
      · exact chain_19_P_m2_i0_r9_ok
      · exact chain_19_P_m2_i0_r10_ok
      · exact chain_19_P_m2_i0_r11_ok

def B_mid3_nineteen_W_P : ℚ := 743

def chain_19_P_m3_i0_r4 : WIntervalChainRat := {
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
        Rs := [1 / 380, 1 / 180, 3 / 340, 7 / 400, 51 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 29 / 500, 131 / 2000, 149 / 2000, 41 / 500, 13 / 140, 7 / 60],
        ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 67977 / 100000000, 22659 / 25000000, 120849 / 100000000, 161133 / 100000000, 53711 / 25000000, 286459 / 100000000, 190973 / 50000000, 254631 / 50000000, 679017 / 100000000, 905357 / 100000000, 399053 / 20000000],
        B' := 86291 / 100,
        cert := { m := 1725, r := 41 / 50, t := 4 }
      },
      closures := [
        ((4, 13), .pdd (72 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .pdd (33 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 15), .pdd (39 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 11), .pdd (241 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (57 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (33) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .pdd (379 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 10), .pdd (411 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 11), .pdd (499 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 12), .pdd (591 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 13), .pdd (683 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 9), .pdd (731 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 10), .pdd (921 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 11), .pdd (112) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 12), .pdd (132) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 8), .pdd (110) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 9), .pdd (144) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 10), .pdd (182) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 11), .pdd (221) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 7), .pdd (199) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 8), .pdd (277) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 9), .pdd (366) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 10), .pdd (460) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 7), .pdd (432) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 8), .pdd (603) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 9), .pdd (794) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 6), .pdd (567) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 7), .pdd (853) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 8), .pdd (1190) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 6), .pdd (1190) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 7), .pdd (1800) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    },
    {
      lamPrev := 1925500000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 23 / 2000, 9 / 400, 31 / 1000, 43 / 1000, 53 / 1000, 3 / 50, 131 / 2000, 41 / 500, 41 / 500, 91 / 1000, 53 / 500, 7 / 60],
        ds := [2769 / 100000000, 4787 / 50000000, 811 / 2000000, 39621 / 50000000, 105657 / 100000000, 35219 / 25000000, 37567 / 20000000, 250447 / 100000000, 33393 / 10000000, 445241 / 100000000, 118731 / 20000000, 39577 / 5000000, 1055387 / 100000000, 1407183 / 100000000],
        B' := 16887 / 20,
        cert := { m := 1688, r := 7 / 10, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (129 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 12), .pdd (92 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (201 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .pdd (22) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 15), .pdd (124 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 10), .pdd (172 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 11), .pdd (77 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (213 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (93 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .pdd (51) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 9), .pdd (57) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 10), .pdd (65) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 11), .pdd (729 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 12), .pdd (403 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 13), .pdd (881 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 8), .pdd (101) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 9), .pdd (118) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 10), .pdd (135) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 11), .pdd (151) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 12), .pdd (167) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 7), .pdd (198) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 8), .pdd (236) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 9), .pdd (275) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 10), .pdd (313) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 11), .pdd (351) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 7), .pdd (484) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 8), .pdd (577) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 9), .pdd (671) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 10), .pdd (766) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 6), .pdd (578) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 7), .pdd (703) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 8), .pdd (837) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 9), .pdd (974) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 6), .pdd (1730) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 7), .pdd (2110) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 8), .pdd (2510) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 5), .pdd (2790) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 6), .pdd (3410) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 7), .pdd (4150) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((13, 5), .pdd (4150) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((13, 6), .pdd (5070) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    },
    {
      lamPrev := 273080000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 3 / 200, 53 / 2000, 7 / 200, 93 / 2000, 109 / 2000, 131 / 2000, 31 / 400, 41 / 500, 193 / 2000, 53 / 500, 53 / 500, 7 / 60],
        ds := [2769 / 100000000, 2907 / 25000000, 29601 / 50000000, 78937 / 100000000, 421 / 400000, 70167 / 50000000, 187113 / 100000000, 49897 / 20000000, 332647 / 100000000, 44353 / 10000000, 295687 / 50000000, 788499 / 100000000, 1051333 / 100000000, 700889 / 50000000],
        B' := 83931 / 100,
        cert := { m := 1678, r := 31 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (399 / 50) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 14), .pdd (69 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 15), .pdd (151 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 11), .pdd (239 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 12), .pdd (251 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (263 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .pdd (139 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((5, 10), .pdd (266 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 11), .pdd (281 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (296 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (62) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((6, 8), .pdd (468 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 9), .pdd (199 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 10), .pdd (106) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 11), .pdd (112) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 12), .pdd (118) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 13), .pdd (123) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 7), .pdd (201) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 8), .pdd (213) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 9), .pdd (227) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 10), .pdd (241) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 11), .pdd (254) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 12), .pdd (268) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 7), .pdd (392) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 8), .pdd (416) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 9), .pdd (442) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 10), .pdd (469) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 11), .pdd (496) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 6), .pdd (692) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 7), .pdd (721) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 8), .pdd (764) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 9), .pdd (813) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 10), .pdd (863) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 5), .pdd (2780) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 6), .pdd (2730) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 7), .pdd (2850) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 8), .pdd (3020) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 5), .pdd (5390) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 6), .pdd (5300) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 7), .pdd (5520) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    },
    {
      lamPrev := 160670000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 31 / 2000, 57 / 2000, 19 / 500, 193 / 4000, 23 / 400, 131 / 2000, 31 / 400, 41 / 500, 51 / 500, 53 / 500, 53 / 500, 247 / 2000],
        ds := [2769 / 100000000, 2907 / 25000000, 16461 / 25000000, 87793 / 100000000, 58529 / 50000000, 78039 / 50000000, 26013 / 12500000, 277473 / 100000000, 92491 / 25000000, 246643 / 50000000, 131543 / 20000000, 438477 / 50000000, 146159 / 12500000, 1606339 / 100000000],
        B' := 82691 / 100,
        cert := { m := 1653, r := 41 / 50, t := 4 }
      },
      closures := [
        ((3, 13), .pdd (72 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 14), .pdd (151 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 15), .pdd (82 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 11), .pdd (253 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 12), .pdd (263 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (136 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .pdd (57 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((5, 9), .pdd (264 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 10), .pdd (55) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 11), .pdd (286 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (297 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (123 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((6, 8), .pdd (108) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 9), .pdd (112) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 10), .pdd (117) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 11), .pdd (121) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 12), .pdd (126) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 13), .pdd (130) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 7), .pdd (227) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 8), .pdd (233) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 9), .pdd (242) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 10), .pdd (252) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 11), .pdd (262) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 12), .pdd (272) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 5), .pdd (3190) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 6), .pdd (2960) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 7), .pdd (2960) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 8), .pdd (3040) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((14, 4), .pdd (39400) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((14, 5), .pdd (29300) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    },
    {
      lamPrev := 43533000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 61 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 53 / 500, 63 / 500, 141 / 1000],
        ds := [2769 / 100000000, 26127 / 100000000, 86389 / 100000000, 57593 / 50000000, 76791 / 50000000, 204777 / 100000000, 68259 / 25000000, 22753 / 6250000, 242699 / 50000000, 323599 / 50000000, 862931 / 100000000, 46023 / 4000000, 1534101 / 100000000, 2045469 / 100000000],
        B' := 39427 / 50,
        cert := { m := 1577, r := 2 / 25, t := 2 }
      },
      closures := [
        ((2, 16), .pdd (847 / 100) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 17), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 13), .pdd (81 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 14), .pdd (83 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 15), .pdd (177 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 10), .pdd (341 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 11), .pdd (341 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 12), .pdd (343 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (69 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .pdd (353 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((5, 9), .pdd (791 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 10), .pdd (392 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 11), .pdd (392 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (394 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (397 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((8, 6), .pdd (976) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 7), .pdd (880) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 8), .pdd (837) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 9), .pdd (817) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 10), .pdd (811) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 11), .pdd (811) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 5), .pdd (4370) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 6), .pdd (3510) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 7), .pdd (3160) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 8), .pdd (3010) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 9), .pdd (2940) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((13, 4), .pdd (39200) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((13, 5), .pdd (23500) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((13, 6), .pdd (18900) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((14, 4), .pdd (60900) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((14, 5), .pdd (36500) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    },
    {
      lamPrev := 767270000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 3 / 200, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000, 613 / 4000],
        ds := [4899 / 100000000, 15231 / 20000000, 101541 / 100000000, 33847 / 25000000, 90259 / 50000000, 240691 / 100000000, 160461 / 50000000, 427897 / 100000000, 57053 / 10000000, 760707 / 100000000, 1014277 / 100000000, 135237 / 10000000, 45079 / 2500000, 1202107 / 50000000],
        B' := 37727 / 50,
        cert := { m := 1509, r := 2 / 25, t := 2 }
      },
      closures := [
        ((1, 18), .dmax { m := 1486, r := 0, t := 1 }),
        ((2, 14), .pdd (66 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 15), .pdd (131 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 16), .pdd (66 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 17), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 11), .pdd (213 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 12), .pdd (193 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 13), .pdd (357 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 14), .pdd (339 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 10), .pdd (124) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 11), .pdd (109) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 12), .pdd (496 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (917 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((12, 4), .pdd (588000) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 5), .pdd (180000) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 6), .pdd (92400) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 7), .pdd (60500) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((13, 4), .pdd (872000) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((13, 5), .pdd (267000) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((13, 6), .pdd (137000) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((14, 3), .pdd (12000000) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((14, 4), .pdd (1160000) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((14, 5), .pdd (356000) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    },
    {
      lamPrev := 21399000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000, 613 / 4000],
        ds := [2559 / 10000000, 3799 / 5000000, 10131 / 10000000, 3377 / 2500000, 18011 / 10000000, 4803 / 2000000, 1601 / 500000, 21347 / 5000000, 28463 / 5000000, 37951 / 5000000, 101203 / 10000000, 67469 / 5000000, 89959 / 5000000, 239891 / 10000000],
        B' := 73911 / 100,
        cert := { m := 1478, r := 11 / 50, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (153 / 50) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((1, 17), .dmax { m := 1486, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1486, r := 0, t := 1 }),
        ((2, 13), .pdd (871 / 100) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((2, 14), .pdd (214 / 25) { m := 1509, r := 0, t := 1 } 755 0 0 1),
        ((2, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1486, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_P_m3_i0_r4_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid3_nineteen_W_P (some B_mid2_nineteen_W_P) caps_19_w19_2 chain_19_P_m3_i0_r4 = true := by
  decide +kernel

def chain_19_P_m3_i0_r5 : WIntervalChainRat := {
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
        Rs := [1 / 380, 1 / 180, 21 / 2000, 19 / 1000, 7 / 250, 7 / 200, 43 / 1000, 53 / 1000, 63 / 1000, 131 / 2000, 161 / 2000, 41 / 500, 13 / 140],
        ds := [2769 / 100000000, 4787 / 50000000, 31751 / 100000000, 67719 / 100000000, 90293 / 100000000, 120391 / 100000000, 80261 / 50000000, 21403 / 10000000, 142687 / 50000000, 380499 / 100000000, 126833 / 25000000, 676443 / 100000000, 36077 / 4000000],
        B' := 42557 / 50,
        cert := { m := 1702, r := 7 / 25, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (193 / 20) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 16), .pdd (11) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (78 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .pdd (92 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 15), .pdd (107 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 11), .pdd (243 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (283 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (34) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .pdd (201 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 10), .pdd (248 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 11), .pdd (296 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 12), .pdd (691 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 13), .pdd (83) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 9), .pdd (901 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 10), .pdd (111) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 11), .pdd (133) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 12), .pdd (155) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 8), .pdd (138) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 9), .pdd (178) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 10), .pdd (219) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 11), .pdd (262) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 7), .pdd (200) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 8), .pdd (270) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 9), .pdd (347) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 10), .pdd (428) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 7), .pdd (564) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 8), .pdd (762) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 9), .pdd (978) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 6), .pdd (575) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 7), .pdd (827) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 8), .pdd (1120) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 6), .pdd (1630) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 7), .pdd (2350) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    },
    {
      lamPrev := 448650000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 3 / 200, 47 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 131 / 2000, 7 / 100, 41 / 500, 33 / 400, 53 / 500, 53 / 500],
        ds := [2769 / 100000000, 4787 / 50000000, 527 / 800000, 43917 / 50000000, 14639 / 12500000, 3123 / 2000000, 1041 / 500000, 347 / 125000, 185067 / 50000000, 61689 / 12500000, 658017 / 100000000, 219339 / 25000000, 73113 / 6250000],
        B' := 1639 / 2,
        cert := { m := 1639, r := 0, t := 1 }
      },
      closures := [
        ((3, 14), .pdd (121 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 15), .pdd (67 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 12), .pdd (231 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (26) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .pdd (29) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((5, 10), .pdd (197 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 11), .pdd (214 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (461 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (259 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((6, 9), .pdd (841 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 10), .pdd (461 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 11), .pdd (100) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 12), .pdd (108) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 13), .pdd (121) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 8), .pdd (157) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 9), .pdd (174) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 10), .pdd (191) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 11), .pdd (207) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 12), .pdd (223) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 7), .pdd (255) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 8), .pdd (286) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 9), .pdd (317) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 10), .pdd (347) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 11), .pdd (377) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 6), .pdd (578) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 7), .pdd (647) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 8), .pdd (724) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 9), .pdd (803) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 10), .pdd (881) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 6), .pdd (1030) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 7), .pdd (1160) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 8), .pdd (1300) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 9), .pdd (1440) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 5), .pdd (2790) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 6), .pdd (3030) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 7), .pdd (3390) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 8), .pdd (3790) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 5), .pdd (2960) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 6), .pdd (3210) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 7), .pdd (3600) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((13, 5), .pdd (8350) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((13, 6), .pdd (9080) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    },
    {
      lamPrev := 16051000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 1 / 50, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 9 / 80, 533 / 4000],
        ds := [2769 / 100000000, 26127 / 100000000, 100113 / 100000000, 26697 / 20000000, 177981 / 100000000, 237309 / 100000000, 79103 / 25000000, 421883 / 100000000, 562511 / 100000000, 150003 / 20000000, 50001 / 5000000, 16667 / 1250000, 2039521 / 100000000],
        B' := 19123 / 25,
        cert := { m := 1529, r := 21 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (103 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 17), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 12), .pdd (18) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 13), .pdd (94 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 14), .pdd (99 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 15), .pdd (207 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 10), .pdd (393 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 11), .pdd (193 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 12), .pdd (191 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (399 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .pdd (419 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((5, 9), .pdd (492 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 10), .pdd (191 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 11), .pdd (469 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (464 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (971 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((6, 8), .pdd (238) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 9), .pdd (226) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 10), .pdd (219) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 11), .pdd (215) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 12), .pdd (213) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 13), .pdd (223) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 7), .pdd (559) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 8), .pdd (513) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 9), .pdd (488) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 10), .pdd (473) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 11), .pdd (465) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 12), .pdd (460) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 6), .pdd (1360) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 7), .pdd (1170) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 8), .pdd (1070) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 9), .pdd (1020) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 10), .pdd (987) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 11), .pdd (969) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 6), .pdd (2660) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 7), .pdd (2280) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 8), .pdd (2100) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 9), .pdd (1990) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 10), .pdd (1930) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 5), .pdd (6480) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 6), .pdd (4870) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 7), .pdd (4190) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 8), .pdd (3840) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 9), .pdd (3650) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 5), .pdd (11300) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 6), .pdd (8480) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 7), .pdd (7290) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 8), .pdd (6690) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 4), .pdd (38800) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 5), .pdd (21100) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 6), .pdd (15800) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 7), .pdd (13600) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((13, 4), .pdd (49700) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((13, 5), .pdd (27000) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((13, 6), .pdd (20300) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    },
    {
      lamPrev := 51328000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000],
        ds := [1439 / 10000000, 3863 / 5000000, 5151 / 5000000, 13737 / 10000000, 18317 / 10000000, 24423 / 10000000, 8141 / 2500000, 43419 / 10000000, 14473 / 2500000, 7719 / 1000000, 102921 / 10000000, 137229 / 10000000, 182973 / 10000000],
        B' := 36863 / 50,
        cert := { m := 1474, r := 13 / 25, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (11 / 2) { m := 1529, r := 0, t := 1 } 765 0 0 1),
        ((1, 18), .dmax { m := 1486, r := 0, t := 1 }),
        ((2, 13), .pdd (153 / 10) { m := 1529, r := 0, t := 1 } 765 0 0 1),
        ((2, 14), .pdd (15) { m := 1529, r := 0, t := 1 } 765 0 0 1),
        ((2, 15), .pdd (74 / 5) { m := 1529, r := 0, t := 1 } 765 0 0 1),
        ((2, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 11), .pdd (473 / 10) { m := 1529, r := 0, t := 1 } 765 0 0 1),
        ((3, 12), .pdd (427 / 10) { m := 1529, r := 0, t := 1 } 765 0 0 1),
        ((3, 13), .pdd (413 / 10) { m := 1529, r := 0, t := 1 } 765 0 0 1),
        ((3, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((12, 4), .pdd (625000) { m := 1529, r := 0, t := 1 } 765 0 0 1),
        ((12, 5), .pdd (202000) { m := 1529, r := 0, t := 1 } 765 0 0 1),
        ((12, 6), .pdd (105000) { m := 1529, r := 0, t := 1 } 765 0 0 1),
        ((12, 7), .pdd (68800) { m := 1529, r := 0, t := 1 } 765 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m3_i0_r5_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid3_nineteen_W_P (some B_mid2_nineteen_W_P) caps_19_w19_2 chain_19_P_m3_i0_r5 = true := by
  decide +kernel

def chain_19_P_m3_i0_r6 : WIntervalChainRat := {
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
        Rs := [1 / 380, 1 / 180, 23 / 2000, 1 / 50, 57 / 2000, 3 / 80, 93 / 2000, 53 / 1000, 131 / 2000, 71 / 1000, 41 / 500, 41 / 500],
        ds := [2769 / 100000000, 4787 / 50000000, 811 / 2000000, 3567 / 5000000, 95121 / 100000000, 31707 / 25000000, 33821 / 20000000, 112737 / 50000000, 300633 / 100000000, 80169 / 20000000, 534461 / 100000000, 142523 / 20000000],
        B' := 16573 / 20,
        cert := { m := 1657, r := 3 / 10, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (62 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 12), .pdd (92 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (43 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .pdd (124 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((5, 11), .pdd (351 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (42) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (491 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((6, 9), .pdd (269 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 10), .pdd (318 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 11), .pdd (382 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 12), .pdd (913 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 13), .pdd (107) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 8), .pdd (474 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 9), .pdd (115) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 10), .pdd (136) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 11), .pdd (163) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 12), .pdd (195) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 8), .pdd (227) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 9), .pdd (275) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 10), .pdd (325) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 11), .pdd (391) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 7), .pdd (311) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 8), .pdd (391) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 9), .pdd (475) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 10), .pdd (561) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 6), .pdd (570) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 7), .pdd (747) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 8), .pdd (940) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 9), .pdd (1140) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 6), .pdd (1030) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 7), .pdd (1350) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 8), .pdd (1700) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 6), .pdd (3150) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 7), .pdd (4120) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    },
    {
      lamPrev := 33699000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 53 / 500],
        ds := [2769 / 100000000, 26127 / 100000000, 44407 / 50000000, 118419 / 100000000, 157893 / 100000000, 8421 / 4000000, 280701 / 100000000, 93567 / 25000000, 19961 / 4000000, 665367 / 100000000, 221789 / 25000000, 9463 / 800000],
        B' := 76833 / 100,
        cert := { m := 1536, r := 33 / 50, t := 6 }
      },
      closures := [
        ((2, 16), .pdd (879 / 100) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 17), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 13), .pdd (163 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 14), .pdd (173 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 15), .pdd (92 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 11), .pdd (33) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 12), .pdd (178 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (381 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .pdd (203 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((5, 9), .pdd (322 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 10), .pdd (326 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 11), .pdd (691 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (743 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (398 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((6, 8), .pdd (147) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 9), .pdd (148) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 10), .pdd (150) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 11), .pdd (159) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 12), .pdd (171) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 13), .pdd (183) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 7), .pdd (324) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 8), .pdd (318) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 9), .pdd (319) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 10), .pdd (323) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 11), .pdd (342) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 12), .pdd (369) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 6), .pdd (717) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 7), .pdd (676) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 8), .pdd (664) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 9), .pdd (666) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 10), .pdd (674) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 11), .pdd (714) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 6), .pdd (1410) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 7), .pdd (1320) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 8), .pdd (1300) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 9), .pdd (1300) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 10), .pdd (1320) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 5), .pdd (3020) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 6), .pdd (2580) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 7), .pdd (2430) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 8), .pdd (2390) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 9), .pdd (2390) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 5), .pdd (5260) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 6), .pdd (4490) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 7), .pdd (4220) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 8), .pdd (4150) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 5), .pdd (12600) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 6), .pdd (10800) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((12, 7), .pdd (10100) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    },
    {
      lamPrev := 58933000000000000000000000000000000000,
      nextRow := {
        Rs := [3 / 500, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000],
        ds := [1439 / 10000000, 1989 / 2500000, 10609 / 10000000, 7073 / 5000000, 9431 / 5000000, 503 / 200000, 16767 / 5000000, 5589 / 1250000, 59617 / 10000000, 7949 / 1000000, 105987 / 10000000, 141317 / 10000000],
        B' := 3626 / 5,
        cert := { m := 1450, r := 2 / 5, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (327 / 50) { m := 1536, r := 0, t := 1 } 769 0 0 1),
        ((1, 18), .dmax { m := 1486, r := 0, t := 1 }),
        ((2, 13), .pdd (193 / 10) { m := 1536, r := 0, t := 1 } 769 0 0 1),
        ((2, 14), .pdd (93 / 5) { m := 1536, r := 0, t := 1 } 769 0 0 1),
        ((2, 15), .pdd (181 / 10) { m := 1536, r := 0, t := 1 } 769 0 0 1),
        ((2, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 11), .pdd (291 / 5) { m := 1536, r := 0, t := 1 } 769 0 0 1),
        ((3, 12), .pdd (273 / 5) { m := 1536, r := 0, t := 1 } 769 0 0 1),
        ((3, 13), .pdd (52) { m := 1536, r := 0, t := 1 } 769 0 0 1),
        ((3, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 10), .pdd (166) { m := 1536, r := 0, t := 1 } 769 0 0 1),
        ((4, 11), .pdd (149) { m := 1536, r := 0, t := 1 } 769 0 0 1),
        ((4, 12), .pdd (140) { m := 1536, r := 0, t := 1 } 769 0 0 1),
        ((4, 13), .pdd (134) { m := 1536, r := 0, t := 1 } 769 0 0 1),
        ((4, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((12, 4), .pdd (1120000) { m := 1536, r := 0, t := 1 } 769 0 0 1),
        ((12, 5), .pdd (311000) { m := 1536, r := 0, t := 1 } 769 0 0 1),
        ((12, 6), .pdd (148000) { m := 1536, r := 0, t := 1 } 769 0 0 1),
        ((12, 7), .pdd (91200) { m := 1536, r := 0, t := 1 } 769 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m3_i0_r6_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid3_nineteen_W_P (some B_mid2_nineteen_W_P) caps_19_w19_2 chain_19_P_m3_i0_r6 = true := by
  decide +kernel

def chain_19_P_m3_i0_r7 : WIntervalChainRat := {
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
        Rs := [1 / 380, 3 / 500, 3 / 200, 47 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 131 / 2000, 33 / 500, 41 / 500, 41 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 36191 / 50000000, 9651 / 10000000, 128681 / 100000000, 6863 / 4000000, 228767 / 100000000, 305023 / 100000000, 203349 / 50000000, 108453 / 20000000, 36151 / 5000000],
        B' := 39021 / 50,
        cert := { m := 1560, r := 21 / 25, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (389 / 50) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 14), .pdd (133 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 15), .pdd (73 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 12), .pdd (257 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (144 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .pdd (319 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((5, 10), .pdd (389 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 11), .pdd (45) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (256 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (573 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((6, 9), .pdd (77) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 10), .pdd (911 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 11), .pdd (105) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 12), .pdd (120) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 13), .pdd (134) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 8), .pdd (136) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 9), .pdd (159) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 10), .pdd (189) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 11), .pdd (218) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 12), .pdd (248) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 7), .pdd (217) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 8), .pdd (248) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 9), .pdd (290) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 10), .pdd (343) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 11), .pdd (397) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 6), .pdd (577) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 7), .pdd (663) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 8), .pdd (757) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 9), .pdd (886) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 10), .pdd (1050) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 6), .pdd (858) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 7), .pdd (986) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 8), .pdd (1130) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 9), .pdd (1320) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 6), .pdd (2570) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 7), .pdd (2960) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 8), .pdd (3370) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    },
    {
      lamPrev := 167870000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500],
        ds := [4899 / 100000000, 82673 / 100000000, 110231 / 100000000, 5879 / 4000000, 195967 / 100000000, 26129 / 10000000, 348387 / 100000000, 116129 / 25000000, 123871 / 20000000, 825807 / 100000000, 275269 / 25000000],
        B' := 3602 / 5,
        cert := { m := 1440, r := 4 / 5, t := 4 }
      },
      closures := [
        ((1, 18), .dmax { m := 1486, r := 0, t := 1 }),
        ((2, 13), .pdd (91 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 14), .pdd (88 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 15), .pdd (171 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 11), .pdd (543 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 12), .pdd (256 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 13), .pdd (49) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 14), .pdd (237 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 10), .pdd (151) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 11), .pdd (140) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 12), .pdd (132) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (126) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((5, 9), .pdd (408) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 10), .pdd (367) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 11), .pdd (339) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (320) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (306) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((6, 8), .pdd (1130) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 9), .pdd (937) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 10), .pdd (842) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 11), .pdd (779) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 12), .pdd (734) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 13), .pdd (702) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 7), .pdd (3310) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 8), .pdd (2440) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 9), .pdd (2020) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 10), .pdd (1820) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 11), .pdd (1680) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 12), .pdd (1590) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 6), .pdd (10800) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 7), .pdd (6910) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 8), .pdd (5080) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 9), .pdd (4220) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 10), .pdd (3790) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 11), .pdd (3510) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 6), .pdd (21200) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 7), .pdd (13500) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 8), .pdd (9960) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 9), .pdd (8270) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 10), .pdd (7440) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 5), .pdd (78400) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 6), .pdd (38900) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 7), .pdd (24800) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 8), .pdd (18300) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 9), .pdd (15200) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 5), .pdd (136000) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 6), .pdd (67600) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 7), .pdd (43200) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((11, 8), .pdd (31800) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m3_i0_r7_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid3_nineteen_W_P (some B_mid2_nineteen_W_P) caps_19_w19_2 chain_19_P_m3_i0_r7 = true := by
  decide +kernel

def chain_19_P_m3_i0_r8 : WIntervalChainRat := {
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
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 57 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 133 / 2000, 31 / 400, 21 / 250],
        ds := [2769 / 100000000, 26127 / 100000000, 103581 / 100000000, 34527 / 25000000, 36829 / 20000000, 245527 / 100000000, 32737 / 10000000, 218247 / 50000000, 581993 / 100000000, 775991 / 100000000],
        B' := 18194 / 25,
        cert := { m := 1455, r := 13 / 25, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (467 / 50) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 17), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 13), .pdd (35 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 14), .pdd (93 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 15), .pdd (98 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 11), .pdd (361 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 12), .pdd (77 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (41) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .pdd (217 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((5, 9), .pdd (649 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 10), .pdd (701 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 11), .pdd (377 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (161 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (857 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((6, 8), .pdd (137) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 9), .pdd (149) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 10), .pdd (161) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 11), .pdd (173) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 12), .pdd (185) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 13), .pdd (197) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 7), .pdd (273) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 8), .pdd (296) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 9), .pdd (322) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 10), .pdd (348) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 11), .pdd (374) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 12), .pdd (399) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 6), .pdd (571) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 7), .pdd (581) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 8), .pdd (631) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 9), .pdd (685) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 10), .pdd (740) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 11), .pdd (796) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 6), .pdd (1100) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 7), .pdd (1120) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 8), .pdd (1210) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 9), .pdd (1320) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 10), .pdd (1420) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 5), .pdd (2770) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 6), .pdd (2480) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 7), .pdd (2530) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 8), .pdd (2750) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((10, 9), .pdd (2980) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m3_i0_r8_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid3_nineteen_W_P (some B_mid2_nineteen_W_P) caps_19_w19_2 chain_19_P_m3_i0_r8 = true := by
  decide +kernel

def chain_19_P_m3_i0_r9 : WIntervalChainRat := {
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
        Rs := [1 / 380, 13 / 1000, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400],
        ds := [2769 / 100000000, 64823 / 100000000, 119881 / 100000000, 79921 / 50000000, 213123 / 100000000, 56833 / 20000000, 378887 / 100000000, 505183 / 100000000, 336789 / 50000000],
        B' := 69499 / 100,
        cert := { m := 1389, r := 49 / 50, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (23 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 15), .pdd (58 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 16), .pdd (59 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 17), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 11), .pdd (131 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 12), .pdd (263 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 13), .pdd (53 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 14), .pdd (267 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 10), .pdd (339 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 11), .pdd (337 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 12), .pdd (135 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (68) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((5, 9), .pdd (168) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 10), .pdd (165) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 11), .pdd (164) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (164) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (165) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((6, 8), .pdd (399) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 9), .pdd (385) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 10), .pdd (378) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 11), .pdd (376) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 12), .pdd (377) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 13), .pdd (379) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 7), .pdd (925) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 8), .pdd (862) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 9), .pdd (831) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 10), .pdd (816) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 11), .pdd (812) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 12), .pdd (813) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 6), .pdd (2200) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 7), .pdd (1930) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 8), .pdd (1800) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 9), .pdd (1730) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 10), .pdd (1700) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 11), .pdd (1690) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 6), .pdd (4320) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 7), .pdd (3780) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 8), .pdd (3520) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 9), .pdd (3400) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((9, 10), .pdd (3340) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m3_i0_r9_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid3_nineteen_W_P (some B_mid2_nineteen_W_P) caps_19_w19_2 chain_19_P_m3_i0_r9 = true := by
  decide +kernel

def chain_19_P_m3_i0_r10 : WIntervalChainRat := {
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
        Rs := [1 / 250, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000],
        ds := [639 / 10000000, 1837 / 2000000, 12247 / 10000000, 1633 / 1000000, 10887 / 5000000, 29033 / 10000000, 38711 / 10000000, 10323 / 2000000],
        B' := 68843 / 100,
        cert := { m := 1376, r := 43 / 50, t := 4 }
      },
      closures := [
        ((1, 17), .pdd (747 / 100) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((1, 18), .dmax { m := 1486, r := 0, t := 1 }),
        ((2, 13), .pdd (191 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 14), .pdd (92 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 15), .pdd (179 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 11), .pdd (288 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 12), .pdd (54) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 13), .pdd (103 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 14), .pdd (248 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 10), .pdd (161) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 11), .pdd (148) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 12), .pdd (139) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (132) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((5, 9), .pdd (438) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 10), .pdd (391) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 11), .pdd (360) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (337) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (321) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((6, 8), .pdd (1180) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 9), .pdd (1010) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 10), .pdd (898) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 11), .pdd (826) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 12), .pdd (775) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 13), .pdd (738) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 7), .pdd (3180) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 8), .pdd (2540) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 9), .pdd (2170) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 10), .pdd (1940) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 11), .pdd (1780) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 12), .pdd (1670) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 6), .pdd (9320) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 7), .pdd (6640) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 8), .pdd (5300) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 9), .pdd (4530) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 10), .pdd (4050) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((8, 11), .pdd (3720) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m3_i0_r10_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid3_nineteen_W_P (some B_mid2_nineteen_W_P) caps_19_w19_2 chain_19_P_m3_i0_r10 = true := by
  decide +kernel

def chain_19_P_m3_i0_r11 : WIntervalChainRat := {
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
        Rs := [1 / 380, 3 / 250, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400],
        ds := [2769 / 100000000, 6853 / 12500000, 32793 / 25000000, 174897 / 100000000, 58299 / 25000000, 310929 / 100000000, 414573 / 100000000],
        B' := 7397 / 10,
        cert := { m := 1479, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (23 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 15), .pdd (117 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 16), .pdd (12) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((2, 17), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 11), .pdd (123 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 12), .pdd (124 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 13), .pdd (251 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 14), .pdd (51 / 2) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((3, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 10), .pdd (316 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 11), .pdd (316 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 12), .pdd (637 / 10) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 13), .pdd (322 / 5) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((4, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1486, r := 0, t := 1 }),
        ((5, 9), .pdd (155) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 10), .pdd (154) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 11), .pdd (154) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 12), .pdd (155) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 13), .pdd (157) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((5, 14), .dmax { m := 1486, r := 0, t := 1 }),
        ((6, 8), .pdd (366) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 9), .pdd (356) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 10), .pdd (353) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 11), .pdd (353) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 12), .pdd (355) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((6, 13), .pdd (359) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 7), .pdd (837) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 8), .pdd (790) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 9), .pdd (769) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 10), .pdd (761) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 11), .pdd (762) { m := 1542, r := 0, t := 1 } 771 0 0 1),
        ((7, 12), .pdd (767) { m := 1542, r := 0, t := 1 } 771 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_m3_i0_r11_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_mid3_nineteen_W_P (some B_mid2_nineteen_W_P) caps_19_w19_2 chain_19_P_m3_i0_r11 = true := by
  decide +kernel

private def Wlo_19_P_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_19_P_m3 (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 19 / 2

private def capsOf_19_P_m3 (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_19_w19_2

private def chainOf_19_P_m3 (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_19_P_m3_i0_r4
  | _, 1 => chain_19_P_m3_i0_r5
  | _, 2 => chain_19_P_m3_i0_r6
  | _, 3 => chain_19_P_m3_i0_r7
  | _, 4 => chain_19_P_m3_i0_r8
  | _, 5 => chain_19_P_m3_i0_r9
  | _, 6 => chain_19_P_m3_i0_r10
  | _, _ => chain_19_P_m3_i0_r11

private def ivList_19_P_m3 : List (Fin 1) := List.finRange 1

private theorem log_speedProd_lt_nineteen_W_P_m3
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_nineteen_W_P.toFinset, q ∣ speedProd v)
    (v : Fin 19 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid3_nineteen_W_P : ℝ) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_nineteen_W_P primes_nineteen_W_P
    743 8 67 1000 modulus_nineteen_W_P primes_nineteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_nineteen_W_P.toFinset, q) = NQ_nineteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_nineteen_W_P_eq.symm)
  have hdvd : 232792560 * NQ_nineteen_W_P ∣ speedProd v := by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_19_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 19) (M := 128)
    (by omega) hprev v hv hprim
    (D := 232792560) (N_Q := NQ_nineteen_W_P) (Q := primes_nineteen_W_P.toFinset) (facs := facsBase19)
    (tab := GcdShiftGen.dmaxTable 19) (Mn := StagedCells.sharpM_19)
    (B_mid := B_mid3_nineteen_W_P) (B_prior := (some B_mid2_nineteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_19_ok hdvd GcdShiftGen.checkDmaxTable_19_ok sharpM_19_bound_staged
    (fun Bp h => by cases h; exact log_speedProd_lt_nineteen_W_P_m2 hprev hprime_divs v hv hprim)
    ivList_19_P_m3 Wlo_19_P_m3 Whi_19_P_m3 capsOf_19_P_m3 (fun _ => Fin 8) chainOf_19_P_m3
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_19_P_m3], by norm_num [Wlo_19_P_m3]; linarith, by norm_num [Whi_19_P_m3]; linarith⟩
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
    · have hrcap : scCap19 r a ≤ (chainOf_19_P_m3 iv ⟨r - 4, by omega⟩).Dcell := by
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
      have hr_eq : (chainOf_19_P_m3 iv ⟨r - 4, by omega⟩).r = r := by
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
    · have hr_eq : (chainOf_19_P_m3 iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_19_P_m3 iv ⟨7, by omega⟩).Dcell = 116490258898219 := by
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
      · rw [show chainOf_19_P_m3 ⟨0, hiv⟩ ⟨0, hck⟩ = chain_19_P_m3_i0_r4 from rfl]; dsimp only [chain_19_P_m3_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2747 / 4) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m3 ⟨0, hiv⟩ ⟨1, hck⟩ = chain_19_P_m3_i0_r5 from rfl]; dsimp only [chain_19_P_m3_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (55229 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m3 ⟨0, hiv⟩ ⟨2, hck⟩ = chain_19_P_m3_i0_r6 from rfl]; dsimp only [chain_19_P_m3_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (44261 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m3 ⟨0, hiv⟩ ⟨3, hck⟩ = chain_19_P_m3_i0_r7 from rfl]; dsimp only [chain_19_P_m3_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (35347 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m3 ⟨0, hiv⟩ ⟨4, hck⟩ = chain_19_P_m3_i0_r8 from rfl]; dsimp only [chain_19_P_m3_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2811 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m3 ⟨0, hiv⟩ ⟨5, hck⟩ = chain_19_P_m3_i0_r9 from rfl]; dsimp only [chain_19_P_m3_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (11127 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m3 ⟨0, hiv⟩ ⟨6, hck⟩ = chain_19_P_m3_i0_r10 from rfl]; dsimp only [chain_19_P_m3_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (1277 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_19_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P_m3 ⟨0, hiv⟩ ⟨7, hck⟩ = chain_19_P_m3_i0_r11 from rfl]; dsimp only [chain_19_P_m3_i0_r11]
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
        (by simpa [capsOf_19_P_m3, caps_19_w19_2] using hRle) (by simpa [capsOf_19_P_m3, caps_19_w19_2] using hcap_ne) s hs
      simpa [Whi_19_P_m3] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_19_P_m3_i0_r4_ok
      · exact chain_19_P_m3_i0_r5_ok
      · exact chain_19_P_m3_i0_r6_ok
      · exact chain_19_P_m3_i0_r7_ok
      · exact chain_19_P_m3_i0_r8_ok
      · exact chain_19_P_m3_i0_r9_ok
      · exact chain_19_P_m3_i0_r10_ok
      · exact chain_19_P_m3_i0_r11_ok

def chain_19_P_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 976144 / 2747,
  Dcell := 169,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40, 13 / 140, 7 / 60],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000, 1198859 / 100000000, 399053 / 20000000],
    B' := 177677 / 200,
    cert := { m := 1776, r := 77 / 100, t := 6 }
  },
  steps := [
    {
      lamPrev := 28142000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 9 / 1000, 37 / 2000, 27 / 1000, 7 / 200, 43 / 1000, 53 / 1000, 1 / 16, 131 / 2000, 81 / 1000, 41 / 500, 13 / 140, 7 / 60],
        ds := [2769 / 100000000, 4787 / 50000000, 5013 / 25000000, 4247 / 6250000, 90603 / 100000000, 24161 / 20000000, 80537 / 50000000, 107383 / 50000000, 57271 / 20000000, 381807 / 100000000, 127269 / 25000000, 42423 / 6250000, 14141 / 1562500, 399053 / 20000000],
        B' := 34493 / 40,
        cert := { m := 1724, r := 13 / 20, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (131 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 16), .pdd (43 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 13), .pdd (137 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 14), .pdd (187 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 15), .pdd (64 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 11), .pdd (29 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 12), .pdd (109 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 13), .pdd (77 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 14), .pdd (21 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 10), .pdd (51 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 11), .pdd (83 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 12), .pdd (499 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 13), .pdd (141 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 9), .pdd (253 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 10), .pdd (229 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 11), .pdd (149 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 12), .pdd (56 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 8), .pdd (239 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 9), .pdd (499 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 10), .pdd (903 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 11), .pdd (147 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 7), .pdd (93 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 8), .pdd (239 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 9), .pdd (999 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 10), .pdd (181 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 7), .pdd (513 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 8), .pdd (66 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 9), .pdd (55 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 6), .pdd (211 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 7), .pdd (367 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 8), .pdd (94 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 6), .pdd (153 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 7), .pdd (213 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    },
    {
      lamPrev := 1811300000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 3 / 250, 47 / 2000, 67 / 2000, 43 / 1000, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500, 41 / 500, 207 / 2000, 53 / 500, 7 / 60],
        ds := [2769 / 100000000, 4787 / 50000000, 45249 / 100000000, 79173 / 100000000, 26391 / 25000000, 140753 / 100000000, 187671 / 100000000, 250229 / 100000000, 333639 / 100000000, 111213 / 25000000, 593137 / 100000000, 15817 / 2000000, 1054467 / 100000000, 1405957 / 100000000],
        B' := 4217 / 5,
        cert := { m := 1686, r := 4 / 5, t := 6 }
      },
      closures := [
        ((3, 14), .pdd (34 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 15), .pdd (89 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 12), .pdd (149 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 13), .pdd (99 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 14), .pdd (257 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 15), .pdd (84 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 10), .pdd (38 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 11), .pdd (57 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 12), .pdd (16 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 13), .pdd (213 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 14), .pdd (553 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 9), .pdd (101 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 10), .pdd (33 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 11), .pdd (247 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 12), .pdd (693 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 13), .pdd (231 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 8), .pdd (227 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 9), .pdd (209 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 10), .pdd (683 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 11), .pdd (51 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 12), .pdd (143 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 7), .pdd (189 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 8), .pdd (413 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 9), .pdd (38 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 10), .pdd (62 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 11), .pdd (93 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 7), .pdd (148 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 8), .pdd (129 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 9), .pdd (119 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 10), .pdd (194 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 6), .pdd (153 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 7), .pdd (859 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 8), .pdd (187 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 9), .pdd (69 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 6), .pdd (919 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 7), .pdd (129 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 8), .pdd (281 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 5), .pdd (63 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 6), .pdd (21 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 7), .pdd (59 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((13, 5), .pdd (161 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((13, 6), .pdd (269 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    },
    {
      lamPrev := 247080000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 3 / 200, 57 / 2000, 3 / 80, 193 / 4000, 23 / 400, 131 / 2000, 31 / 400, 21 / 250, 51 / 500, 53 / 500, 11 / 100, 17 / 125],
        ds := [2769 / 100000000, 2907 / 25000000, 17731 / 25000000, 47283 / 50000000, 15761 / 12500000, 84059 / 50000000, 112079 / 50000000, 149439 / 50000000, 49813 / 12500000, 531339 / 100000000, 708453 / 100000000, 236151 / 25000000, 1259473 / 100000000, 39971 / 1562500],
        B' := 20368 / 25,
        cert := { m := 1629, r := 11 / 25, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (147 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 14), .pdd (173 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 15), .pdd (219 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 11), .pdd (37 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 12), .pdd (197 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 13), .pdd (63 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 14), .pdd (63 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((5, 9), .pdd (8 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 10), .pdd (121 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 11), .pdd (171 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 12), .pdd (114 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 13), .pdd (291 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((6, 8), .pdd (197 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 9), .pdd (331 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 10), .pdd (251 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 11), .pdd (177 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 12), .pdd (236 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 13), .pdd (121 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 7), .pdd (11 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 8), .pdd (17 / 4) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 9), .pdd (357 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 10), .pdd (54 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 11), .pdd (153 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 12), .pdd (102 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 6), .pdd (15 / 4) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 7), .pdd (449 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 8), .pdd (87 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 9), .pdd (146 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 10), .pdd (443 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 5), .pdd (127 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 6), .pdd (17 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 7), .pdd (203 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 8), .pdd (197 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 9), .pdd (331 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 5), .pdd (357 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 6), .pdd (12) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 7), .pdd (143 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 8), .pdd (111 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 5), .pdd (857 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 6), .pdd (287 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 7), .pdd (344 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((13, 4), .pdd (86 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((13, 5), .pdd (41 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((13, 6), .pdd (137 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((14, 4), .pdd (343 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((14, 5), .pdd (41 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    },
    {
      lamPrev := 12071000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 100, 47 / 2000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000, 141 / 1000],
        ds := [2769 / 100000000, 18613 / 50000000, 21567 / 25000000, 4601 / 4000000, 153367 / 100000000, 20449 / 10000000, 136327 / 50000000, 363539 / 100000000, 484719 / 100000000, 161573 / 25000000, 861723 / 100000000, 287241 / 25000000, 1531953 / 100000000, 510651 / 25000000],
        B' := 157067 / 200,
        cert := { m := 1570, r := 67 / 100, t := 6 }
      },
      closures := [
        ((2, 15), .pdd (67 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 16), .pdd (159 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 17), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 12), .pdd (31 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 13), .pdd (93 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 14), .pdd (221 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 15), .pdd (133 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 10), .pdd (123 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 11), .pdd (79 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 12), .pdd (391 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 13), .pdd (117 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 14), .pdd (277 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((5, 9), .pdd (439 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 10), .pdd (597 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 11), .pdd (192 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 12), .pdd (19 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 13), .pdd (57 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((8, 6), .pdd (51 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 7), .pdd (96 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 8), .pdd (311 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 9), .pdd (227 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 10), .pdd (617 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 11), .pdd (397 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 5), .pdd (153 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 6), .pdd (183 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 7), .pdd (69) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 8), .pdd (112) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 9), .pdd (163) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 4), .pdd (119 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 5), .pdd (429 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 6), .pdd (103) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 7), .pdd (194) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((13, 4), .pdd (177 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((13, 5), .pdd (637 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((13, 6), .pdd (153) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((14, 4), .pdd (177 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((14, 5), .pdd (128) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    },
    {
      lamPrev := 547630000000000000000000000000000000000,
      nextRow := {
        Rs := [7 / 2000, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000, 613 / 4000],
        ds := [4899 / 100000000, 15231 / 20000000, 101541 / 100000000, 33847 / 25000000, 90259 / 50000000, 240691 / 100000000, 160461 / 50000000, 427897 / 100000000, 57053 / 10000000, 760707 / 100000000, 1014277 / 100000000, 135237 / 10000000, 45079 / 2500000, 1202107 / 50000000],
        B' := 150907 / 200,
        cert := { m := 1509, r := 7 / 100, t := 2 }
      },
      closures := [
        ((1, 18), .dmax { m := 1484, r := 0, t := 1 }),
        ((2, 13), .pdd (149 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 14), .pdd (167 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 15), .pdd (48 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 16), .pdd (217 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 17), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 11), .pdd (313 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 12), .pdd (179 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 13), .pdd (201 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 14), .pdd (9 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((14, 3), .pdd (74) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((14, 4), .pdd (308) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((14, 5), .pdd (663) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    },
    {
      lamPrev := 21399000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000, 613 / 4000],
        ds := [2559 / 10000000, 3799 / 5000000, 10131 / 10000000, 3377 / 2500000, 18011 / 10000000, 4803 / 2000000, 1601 / 500000, 21347 / 5000000, 28463 / 5000000, 37951 / 5000000, 101203 / 10000000, 67469 / 5000000, 89959 / 5000000, 239891 / 10000000],
        B' := 147821 / 200,
        cert := { m := 1478, r := 21 / 100, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (36 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((1, 17), .dmax { m := 1484, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1484, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_P_i0_r4_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_tgt_nineteen_W_P (some B_mid3_nineteen_W_P) caps_19_w19_2 chain_19_P_i0_r4 = true := by
  decide +kernel

def chain_19_P_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 463524000 / 55229,
  Dcell := 3210,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
  initRow := {
    Rs := [1 / 380, 1 / 180, 3 / 340, 1 / 80, 1 / 60, 3 / 140, 7 / 260, 1 / 30, 9 / 220, 1 / 20, 11 / 180, 3 / 40, 13 / 140],
    ds := [2769 / 100000000, 4787 / 50000000, 9397 / 50000000, 15677 / 50000000, 24303 / 50000000, 14511 / 20000000, 6641 / 6250000, 19311 / 12500000, 112477 / 50000000, 66109 / 20000000, 493777 / 100000000, 756097 / 100000000, 1198859 / 100000000],
    B' := 176247 / 200,
    cert := { m := 1762, r := 47 / 100, t := 4 }
  },
  steps := [
    {
      lamPrev := 10666000000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 180, 11 / 1000, 19 / 1000, 57 / 2000, 7 / 200, 43 / 1000, 53 / 1000, 131 / 2000, 131 / 2000, 41 / 500, 41 / 500, 189 / 2000],
        ds := [2769 / 100000000, 4787 / 50000000, 721 / 2000000, 70083 / 100000000, 23361 / 25000000, 124593 / 100000000, 41531 / 25000000, 221499 / 100000000, 73833 / 25000000, 393777 / 100000000, 131259 / 25000000, 700049 / 100000000, 933399 / 100000000],
        B' := 84667 / 100,
        cert := { m := 1693, r := 17 / 50, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (1303 / 1000) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 16), .pdd (169 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 13), .pdd (161 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 14), .pdd (9 / 4) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 15), .pdd (303 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 11), .pdd (39 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 12), .pdd (58 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 13), .pdd (17 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 14), .pdd (477 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 10), .pdd (123 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 11), .pdd (197 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 12), .pdd (583 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 13), .pdd (857 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 9), .pdd (78 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 10), .pdd (138 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 11), .pdd (883 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 12), .pdd (131 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 8), .pdd (151 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 9), .pdd (123 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 10), .pdd (109 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 11), .pdd (87 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 7), .pdd (21 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 8), .pdd (261 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 9), .pdd (53 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 10), .pdd (94 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 7), .pdd (67 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 8), .pdd (83 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 9), .pdd (169 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 6), .pdd (11 / 4) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 7), .pdd (183 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 8), .pdd (227 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 6), .pdd (837 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 7), .pdd (279 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((13, 5), .pdd (51 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((13, 6), .pdd (68 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    },
    {
      lamPrev := 280400000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 3 / 500, 3 / 200, 51 / 2000, 7 / 200, 93 / 2000, 111 / 2000, 131 / 2000, 31 / 400, 41 / 500, 203 / 2000, 53 / 500, 53 / 500],
        ds := [2769 / 100000000, 2907 / 25000000, 16461 / 25000000, 87793 / 100000000, 58529 / 50000000, 78039 / 50000000, 26013 / 12500000, 277473 / 100000000, 92491 / 25000000, 246643 / 50000000, 131543 / 20000000, 438477 / 50000000, 146159 / 12500000],
        B' := 8177 / 10,
        cert := { m := 1635, r := 2 / 5, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (71 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 14), .pdd (83 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 15), .pdd (211 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 11), .pdd (147 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 12), .pdd (99 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 13), .pdd (27 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 14), .pdd (177 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((5, 10), .pdd (229 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 11), .pdd (82 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 12), .pdd (443 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 13), .pdd (603 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((6, 8), .pdd (171 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 9), .pdd (147 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 10), .pdd (227 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 11), .pdd (651 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 12), .pdd (881 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 13), .pdd (12) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 7), .pdd (93 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 8), .pdd (93 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 9), .pdd (32 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 10), .pdd (99 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 11), .pdd (71 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 12), .pdd (96 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 7), .pdd (379 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 8), .pdd (757 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 9), .pdd (13) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 10), .pdd (101 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 11), .pdd (289 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 6), .pdd (279 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 7), .pdd (697 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 8), .pdd (139 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 9), .pdd (24) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 10), .pdd (371 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 6), .pdd (172 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 7), .pdd (86 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 8), .pdd (172 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 9), .pdd (591 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 5), .pdd (51 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 6), .pdd (907 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 7), .pdd (227 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 8), .pdd (453 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 5), .pdd (301 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 6), .pdd (107 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 7), .pdd (267 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((13, 5), .pdd (17) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((13, 6), .pdd (302 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    },
    {
      lamPrev := 13283000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 1 / 100, 9 / 400, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000],
        ds := [2769 / 100000000, 18613 / 50000000, 103797 / 100000000, 138397 / 100000000, 18453 / 10000000, 6151 / 2500000, 164027 / 50000000, 218703 / 50000000, 72901 / 12500000, 777611 / 100000000, 207363 / 20000000, 1382421 / 100000000, 460807 / 25000000],
        B' := 18977 / 25,
        cert := { m := 1518, r := 4 / 25, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (163 / 125) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 16), .pdd (31 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 17), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 12), .pdd (71 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 13), .pdd (9 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 14), .pdd (56 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 15), .pdd (271 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 10), .pdd (52 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 11), .pdd (68 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 12), .pdd (17 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 13), .pdd (433 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 14), .pdd (537 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((5, 9), .pdd (73 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 10), .pdd (101 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 11), .pdd (33 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 12), .pdd (413 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 13), .pdd (21 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((6, 8), .pdd (561 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 9), .pdd (419 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 10), .pdd (58 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 11), .pdd (76 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 12), .pdd (19) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 13), .pdd (121 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 7), .pdd (363 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 8), .pdd (121 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 9), .pdd (181 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 10), .pdd (25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 11), .pdd (327 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 12), .pdd (41) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 6), .pdd (193 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 7), .pdd (151 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 8), .pdd (253 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 9), .pdd (377 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 10), .pdd (261 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 11), .pdd (341 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 5), .pdd (109 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 6), .pdd (277 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 7), .pdd (272 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 8), .pdd (907 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 9), .pdd (136) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 5), .pdd (19) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 6), .pdd (483 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 7), .pdd (947 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 8), .pdd (158) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 4), .pdd (196 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 5), .pdd (307 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 6), .pdd (779 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 7), .pdd (153) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((13, 4), .pdd (58 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((13, 5), .pdd (228 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((13, 6), .pdd (116) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    },
    {
      lamPrev := 27773000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000, 533 / 4000],
        ds := [2559 / 10000000, 7679 / 10000000, 10287 / 10000000, 3429 / 2500000, 1143 / 625000, 4877 / 2000000, 16257 / 5000000, 43353 / 10000000, 14451 / 2500000, 77073 / 10000000, 20553 / 2000000, 6851 / 500000, 91347 / 5000000],
        B' := 73201 / 100,
        cert := { m := 1464, r := 1 / 50, t := 2 }
      },
      closures := [
        ((1, 16), .pdd (34 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((1, 17), .pdd (147 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((1, 18), .dmax { m := 1484, r := 0, t := 1 }),
        ((2, 13), .pdd (303 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 14), .pdd (84 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 15), .dmax { m := 1484, r := 9 / 10, t := 2 }),
        ((2, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 11), .pdd (683 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 12), .pdd (183 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 13), .pdd (817 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1484, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_P_i0_r5_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_tgt_nineteen_W_P (some B_mid3_nineteen_W_P) caps_19_w19_2 chain_19_P_i0_r5 = true := by
  decide +kernel

def chain_19_P_i0_r6 : WIntervalChainRat := {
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
        Rs := [1 / 380, 1 / 180, 23 / 2000, 43 / 2000, 57 / 2000, 1 / 25, 1 / 20, 111 / 2000, 131 / 2000, 39 / 500, 41 / 500, 11 / 125],
        ds := [2769 / 100000000, 4787 / 50000000, 811 / 2000000, 4119 / 5000000, 1373 / 1250000, 73227 / 50000000, 195273 / 100000000, 52073 / 20000000, 173577 / 50000000, 57859 / 12500000, 617163 / 100000000, 205721 / 25000000],
        B' := 163269 / 200,
        cert := { m := 1632, r := 69 / 100, t := 4 }
      },
      closures := [
        ((3, 15), .pdd (44 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 16), .dmax { m := 1484, r := 9 / 10, t := 2 }),
        ((4, 12), .pdd (141 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 13), .pdd (201 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 14), .pdd (137 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 15), .pdd (359 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 11), .pdd (233 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 12), .pdd (177 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 13), .pdd (507 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((6, 9), .pdd (163 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 10), .pdd (69 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 11), .pdd (443 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 12), .pdd (337 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 13), .pdd (963 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 8), .pdd (173 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 9), .pdd (167 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 10), .pdd (283 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 11), .pdd (91 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 12), .pdd (69 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 7), .pdd (47 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 8), .pdd (217 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 9), .pdd (837 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 10), .pdd (71 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 11), .pdd (114 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 7), .pdd (369 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 8), .pdd (427 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 9), .pdd (33 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 10), .pdd (279 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 6), .pdd (21 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 7), .pdd (319 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 8), .pdd (74 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 9), .pdd (142 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 6), .pdd (53 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 7), .pdd (161 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 8), .pdd (371 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 5), .pdd (257 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 6), .pdd (12) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 7), .pdd (182 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    },
    {
      lamPrev := 9231000000000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 380, 11 / 1000, 47 / 2000, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000],
        ds := [2769 / 100000000, 73 / 160000, 107013 / 100000000, 35671 / 25000000, 95123 / 50000000, 126831 / 50000000, 338217 / 100000000, 450957 / 100000000, 601277 / 100000000, 801703 / 100000000, 534469 / 50000000, 1425251 / 100000000],
        B' := 74533 / 100,
        cert := { m := 1490, r := 33 / 50, t := 4 }
      },
      closures := [
        ((2, 15), .pdd (131 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 16), .pdd (31 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 17), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 12), .pdd (147 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 13), .pdd (187 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 14), .pdd (231 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 15), .pdd (139 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 10), .pdd (41 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 11), .pdd (279 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 12), .pdd (37 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 13), .pdd (471 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 14), .pdd (581 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((5, 9), .pdd (359 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 10), .pdd (249 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 11), .pdd (679 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 12), .pdd (899 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 13), .pdd (57 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((6, 8), .pdd (551 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 9), .pdd (33 / 4) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 10), .pdd (57 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 11), .pdd (78 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 12), .pdd (103 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 13), .pdd (263 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 7), .pdd (178 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 8), .pdd (119 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 9), .pdd (89 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 10), .pdd (247 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 11), .pdd (337 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 12), .pdd (223 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 6), .pdd (377 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 7), .pdd (74 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 8), .pdd (124 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 9), .pdd (186 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 10), .pdd (103 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 11), .pdd (351 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 6), .pdd (74 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 7), .pdd (291 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 8), .pdd (243 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 9), .pdd (364 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 10), .pdd (101) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 5), .pdd (53 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 6), .pdd (271 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 7), .pdd (533 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 8), .pdd (446 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 9), .pdd (134) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 5), .pdd (37 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 6), .pdd (471 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 7), .pdd (464 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 8), .pdd (155) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 4), .pdd (757 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 5), .pdd (299 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 6), .pdd (761 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((12, 7), .pdd (150) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    },
    {
      lamPrev := 5232600000000000000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500, 233 / 2000],
        ds := [2559 / 10000000, 7679 / 10000000, 10593 / 10000000, 3531 / 2500000, 1177 / 625000, 2511 / 1000000, 33481 / 10000000, 22321 / 5000000, 59523 / 10000000, 15873 / 2000000, 5291 / 500000, 70547 / 5000000],
        B' := 36011 / 50,
        cert := { m := 1440, r := 11 / 25, t := 4 }
      },
      closures := [
        ((1, 16), .pdd (19 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((1, 17), .dmax { m := 1484, r := 0, t := 1 }),
        ((1, 18), .dmax { m := 1484, r := 0, t := 1 }),
        ((2, 13), .pdd (23 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 14), .pdd (99 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((2, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 11), .pdd (52 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 12), .pdd (57 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 13), .pdd (62 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1484, r := 0, t := 1 })
      ]
    }
  ]
}

theorem chain_19_P_i0_r6_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_tgt_nineteen_W_P (some B_mid3_nineteen_W_P) caps_19_w19_2 chain_19_P_i0_r6 = true := by
  decide +kernel

def chain_19_P_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 133936198400 / 35347,
  Dcell := 927536,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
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
        Rs := [1 / 380, 3 / 500, 3 / 200, 3 / 125, 7 / 200, 43 / 1000, 53 / 1000, 131 / 2000, 147 / 2000, 41 / 500, 177 / 2000],
        ds := [2769 / 100000000, 2907 / 25000000, 9449 / 12500000, 112829 / 100000000, 150439 / 100000000, 100293 / 50000000, 33431 / 12500000, 178299 / 50000000, 59433 / 12500000, 633953 / 100000000, 845271 / 100000000],
        B' := 76813 / 100,
        cert := { m := 1536, r := 13 / 50, t := 4 }
      },
      closures := [
        ((2, 17), .pdd (7 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 14), .pdd (163 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 15), .pdd (52 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 11), .pdd (73 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 12), .pdd (211 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 13), .pdd (72 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 14), .pdd (379 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((5, 10), .pdd (193 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 11), .pdd (299 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 12), .pdd (108 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 13), .pdd (148 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((6, 9), .pdd (267 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 10), .pdd (453 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 11), .pdd (701 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 12), .pdd (101 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 13), .pdd (139 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 8), .pdd (297 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 9), .pdd (138 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 10), .pdd (937 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 11), .pdd (29 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 12), .pdd (209 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 7), .pdd (129 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 8), .pdd (541 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 9), .pdd (10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 10), .pdd (17) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 11), .pdd (132 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 6), .pdd (211 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 7), .pdd (561 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 8), .pdd (59 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 9), .pdd (109 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 10), .pdd (371 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 6), .pdd (22 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 7), .pdd (117 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 8), .pdd (123 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 9), .pdd (228 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 5), .pdd (253 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 6), .pdd (491 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 7), .pdd (131 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 8), .pdd (549 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    },
    {
      lamPrev := 46064000000000000000000000000000000000,
      nextRow := {
        Rs := [13 / 2000, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000, 51 / 500],
        ds := [1689 / 10000000, 4121 / 5000000, 1099 / 1000000, 7327 / 5000000, 19539 / 10000000, 6513 / 2500000, 34737 / 10000000, 11579 / 2500000, 12351 / 2000000, 82341 / 10000000, 109789 / 10000000],
        B' := 17723 / 25,
        cert := { m := 1417, r := 21 / 25, t := 6 }
      },
      closures := [
        ((1, 16), .pdd (129 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((1, 17), .pdd (141 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((1, 18), .dmax { m := 1484, r := 0, t := 1 }),
        ((2, 13), .pdd (261 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 14), .pdd (293 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 15), .pdd (81 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 11), .pdd (267 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 12), .pdd (619 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 13), .pdd (176 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 10), .pdd (23 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 11), .pdd (137 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 12), .pdd (159 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 13), .pdd (181 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((5, 9), .pdd (114 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 10), .pdd (28) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 11), .pdd (333 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 12), .pdd (387 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 13), .pdd (44) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((6, 8), .pdd (421 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 9), .pdd (523 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 10), .pdd (643 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 11), .pdd (153 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 12), .pdd (444 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 13), .pdd (101) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 7), .pdd (727 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 8), .pdd (91) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 9), .pdd (113) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 10), .pdd (139) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 11), .pdd (165) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 12), .pdd (192) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 6), .pdd (114) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 7), .pdd (152) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 8), .pdd (190) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 9), .pdd (235) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 10), .pdd (290) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 11), .pdd (345) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 6), .pdd (223) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 7), .pdd (297) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 8), .pdd (372) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 9), .pdd (461) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 10), .pdd (568) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 5), .pdd (276) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 6), .pdd (408) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 7), .pdd (545) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 8), .pdd (682) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 9), .pdd (846) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 5), .pdd (480) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 6), .pdd (710) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 7), .pdd (949) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((11, 8), .pdd (1190) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_i0_r7_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_tgt_nineteen_W_P (some B_mid3_nineteen_W_P) caps_19_w19_2 chain_19_P_i0_r7 = true := by
  decide +kernel

def chain_19_P_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 75980724120 / 937,
  Dcell := 15785469,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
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
        Rs := [1 / 380, 17 / 2000, 19 / 1000, 61 / 2000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400, 357 / 4000],
        ds := [2769 / 100000000, 26127 / 100000000, 3609 / 3125000, 156177 / 100000000, 208237 / 100000000, 5553 / 2000000, 1851 / 500000, 493601 / 100000000, 131627 / 20000000, 438757 / 50000000],
        B' := 143709 / 200,
        cert := { m := 1437, r := 9 / 100, t := 4 }
      },
      closures := [
        ((2, 16), .pdd (3 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 17), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 13), .pdd (181 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 14), .pdd (227 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 15), .pdd (139 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 10), .pdd (38 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 11), .pdd (109 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 12), .pdd (74 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 13), .pdd (77 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 14), .pdd (121 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((5, 9), .pdd (9 / 4) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 10), .pdd (87 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 11), .pdd (501 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 12), .pdd (34 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 13), .pdd (177 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((6, 8), .pdd (3) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 9), .pdd (129 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 10), .pdd (8) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 11), .pdd (23 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 12), .pdd (78 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 13), .pdd (203 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 7), .pdd (81 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 8), .pdd (647 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 9), .pdd (111 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 10), .pdd (173 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 11), .pdd (124 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 12), .pdd (337 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 6), .pdd (143 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 7), .pdd (169 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 8), .pdd (27 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 9), .pdd (116 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 10), .pdd (36) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 11), .pdd (259 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 6), .pdd (281 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 7), .pdd (133 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 8), .pdd (132 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 9), .pdd (91 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 10), .pdd (353 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 5), .pdd (333 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 6), .pdd (103 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 7), .pdd (243 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 8), .pdd (97 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((10, 9), .pdd (417 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_i0_r8_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_tgt_nineteen_W_P (some B_mid3_nineteen_W_P) caps_19_w19_2 chain_19_P_i0_r8 = true := by
  decide +kernel

def chain_19_P_i0_r9 : WIntervalChainRat := {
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
        Rs := [1 / 380, 7 / 500, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000, 31 / 400],
        ds := [2769 / 100000000, 37811 / 50000000, 59663 / 50000000, 79551 / 50000000, 212137 / 100000000, 5657 / 2000000, 188567 / 50000000, 251423 / 50000000, 335231 / 50000000],
        B' := 138767 / 200,
        cert := { m := 1387, r := 67 / 100, t := 4 }
      },
      closures := [
        ((2, 14), .pdd (133 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 15), .pdd (157 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 16), .pdd (181 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 17), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 11), .pdd (87 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 12), .pdd (111 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 13), .pdd (273 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 14), .pdd (82 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 10), .pdd (337 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 11), .pdd (112 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 12), .pdd (57 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 13), .pdd (351 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((5, 9), .pdd (29 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 10), .pdd (409 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 11), .pdd (109 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 12), .pdd (139 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 13), .pdd (171 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((6, 8), .pdd (871 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 9), .pdd (133 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 10), .pdd (94 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 11), .pdd (25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 12), .pdd (159 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 13), .pdd (196 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 7), .pdd (11) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 8), .pdd (94 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 9), .pdd (287 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 10), .pdd (203 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 11), .pdd (54) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 12), .pdd (687 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 6), .pdd (113 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 7), .pdd (229 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 8), .pdd (196 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 9), .pdd (60) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 10), .pdd (423 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 11), .pdd (113) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 6), .pdd (221 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 7), .pdd (449 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 8), .pdd (769 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 9), .pdd (118) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((9, 10), .pdd (166) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_i0_r9_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_tgt_nineteen_W_P (some B_mid3_nineteen_W_P) caps_19_w19_2 chain_19_P_i0_r9 = true := by
  decide +kernel

def chain_19_P_i0_r10 : WIntervalChainRat := {
  r := 10,
  X := 809307081719800 / 1277,
  Dcell := 11209239359,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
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
        Rs := [9 / 2000, 2 / 125, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400, 67 / 1000],
        ds := [809 / 10000000, 1147 / 1250000, 2447 / 2000000, 8157 / 5000000, 21753 / 10000000, 5801 / 2000000, 19337 / 5000000, 25783 / 5000000],
        B' := 137249 / 200,
        cert := { m := 1372, r := 49 / 100, t := 6 }
      },
      closures := [
        ((1, 17), .pdd (129 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((1, 18), .dmax { m := 1484, r := 0, t := 1 }),
        ((2, 13), .pdd (197 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 14), .pdd (9 / 4) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 15), .pdd (127 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((2, 17), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 11), .pdd (383 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 12), .pdd (457 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 13), .pdd (133 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 14), .pdd (152 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 10), .pdd (8) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 11), .pdd (246 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 12), .pdd (117 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 13), .pdd (137 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((5, 9), .pdd (76 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 10), .pdd (97 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 11), .pdd (239 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 12), .pdd (57 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 13), .pdd (166 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((6, 8), .pdd (257 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 9), .pdd (174 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 10), .pdd (223 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 11), .pdd (549 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 12), .pdd (131 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 13), .pdd (381 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 7), .pdd (189 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 8), .pdd (111 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 9), .pdd (376 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 10), .pdd (482 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 11), .pdd (119) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 12), .pdd (141) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 6), .pdd (239 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 7), .pdd (394 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 8), .pdd (116) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 9), .pdd (157) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 10), .pdd (201) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((8, 11), .pdd (247) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_i0_r10_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_tgt_nineteen_W_P (some B_mid3_nineteen_W_P) caps_19_w19_2 chain_19_P_i0_r10 = true := by
  decide +kernel

def chain_19_P_i0_r11 : WIntervalChainRat := {
  r := 11,
  X := 16821193384902823600 / 1703,
  Dcell := 116490258898219,
  W_lo := 1 / 2,
  W_hi := 19 / 2,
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
        Rs := [1 / 380, 13 / 1000, 3 / 125, 127 / 4000, 159 / 4000, 193 / 4000, 23 / 400],
        ds := [2769 / 100000000, 64823 / 100000000, 16267 / 12500000, 34703 / 20000000, 115677 / 50000000, 38559 / 12500000, 12853 / 3125000],
        B' := 18462 / 25,
        cert := { m := 1476, r := 24 / 25, t := 6 }
      },
      closures := [
        ((2, 14), .pdd (67 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 15), .pdd (157 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 16), .pdd (91 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((2, 17), .dmax { m := 1484, r := 0, t := 1 }),
        ((3, 11), .pdd (41 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 12), .pdd (209 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 13), .pdd (259 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 14), .pdd (78 / 25) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((3, 15), .dmax { m := 1484, r := 9 / 10, t := 2 }),
        ((3, 16), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 10), .pdd (157 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 11), .pdd (21 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 12), .pdd (269 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 13), .pdd (133 / 20) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((4, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((4, 15), .dmax { m := 1484, r := 0, t := 1 }),
        ((5, 9), .pdd (537 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 10), .pdd (763 / 100) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 11), .pdd (51 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 12), .pdd (131 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 13), .pdd (81 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((5, 14), .dmax { m := 1484, r := 0, t := 1 }),
        ((6, 8), .pdd (399 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 9), .pdd (123 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 10), .pdd (35 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 11), .pdd (47 / 2) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 12), .pdd (30) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((6, 13), .pdd (371 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 7), .pdd (497 / 50) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 8), .pdd (86 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 9), .pdd (133 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 10), .pdd (189 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 11), .pdd (507 / 10) { m := 1486, r := 0, t := 1 } 743 0 0 1),
        ((7, 12), .pdd (324 / 5) { m := 1486, r := 0, t := 1 } 743 0 0 1)
      ]
    }
  ]
}

theorem chain_19_P_i0_r11_ok :
    checkWIntervalChainRat 19 (GcdShiftGen.dmaxTable 19) StagedCells.sharpM_19 NQ_nineteen_W_P facsBase19
      B_tgt_nineteen_W_P (some B_mid3_nineteen_W_P) caps_19_w19_2 chain_19_P_i0_r11 = true := by
  decide +kernel

private def Wlo_19_P (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 1 / 2

private def Whi_19_P (iv : Fin 1) : ℚ :=
  match iv.1 with
  | _ => 19 / 2

private def capsOf_19_P (iv : Fin 1) : List ℚ :=
  match iv.1 with
  | _ => caps_19_w19_2

private def chainOf_19_P (iv : Fin 1) (c : Fin 8) : WIntervalChainRat :=
  match iv.1, c.1 with
  | _, 0 => chain_19_P_i0_r4
  | _, 1 => chain_19_P_i0_r5
  | _, 2 => chain_19_P_i0_r6
  | _, 3 => chain_19_P_i0_r7
  | _, 4 => chain_19_P_i0_r8
  | _, 5 => chain_19_P_i0_r9
  | _, 6 => chain_19_P_i0_r10
  | _, _ => chain_19_P_i0_r11

private def ivList_19_P : List (Fin 1) := List.finRange 1

/-- **Unconditional Multi-Rank `W`-Sliced Track `P` Endpoint for `n = 19` (`k = 20`):**
ZERO `GenumCaps`, ZERO `hcell₁`/`hcell₂`/`hcoloop`, strictly standard Lean axioms. -/
theorem posInt_nineteen_multirank_W_P_of_primeDivs
    (hprev : ∀ m < 19, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primes_nineteen_W_P.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 19 ((1 : ℝ) / (19 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 232792560 B_tgt_nineteen_W_P primes_nineteen_W_P
    743 8 67 1000 modulus_nineteen_W_P primes_nineteen_W_P_primeCert_ok
  have hNQ : (∏ q ∈ primes_nineteen_W_P.toFinset, q) = NQ_nineteen_W_P :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 232792560) (hpc.2.2.1.trans mod_nineteen_W_P_eq.symm)
  have hlog_ge : (B_tgt_nineteen_W_P : ℝ) ≤ Real.log ((232792560 * NQ_nineteen_W_P : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 19 → ℕ, IsCounterexample v → IsPrimitive v →
      232792560 * NQ_nineteen_W_P ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    exact TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 (baseLcm_19_dvd_ce v hv) (hprime_divs v hv hprim)
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 19) (M := 128)
    (by omega) hprev
    (D := 232792560) (N_Q := NQ_nineteen_W_P) (Q := primes_nineteen_W_P.toFinset) (facs := facsBase19)
    (tab := GcdShiftGen.dmaxTable 19) (Mn := StagedCells.sharpM_19)
    (B_tgt := B_tgt_nineteen_W_P) (B_prior := (some B_mid3_nineteen_W_P))
    (by omega) hpc.2.1 hNQ checkDvdFacs_19_ok hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_nineteen_W_P_m3 hprev hprime_divs v hv hprim)
    GcdShiftGen.checkDmaxTable_19_ok sharpM_19_bound_staged
    ivList_19_P Wlo_19_P Whi_19_P capsOf_19_P (fun _ => Fin 8) chainOf_19_P
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    exact ⟨⟨0, by omega⟩, by simp [ivList_19_P], by norm_num [Wlo_19_P]; linarith, by norm_num [Whi_19_P]; linarith⟩
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk ; interval_cases ck <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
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
    · have hrcap : scCap19 r a ≤ (chainOf_19_P iv ⟨r - 4, by omega⟩).Dcell := by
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
      have hr_eq : (chainOf_19_P iv ⟨r - 4, by omega⟩).r = r := by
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
    · have hr_eq : (chainOf_19_P iv ⟨7, by omega⟩).r = 11 := by
        rcases iv with ⟨ivk, hiv⟩; interval_cases ivk ; rfl
      have hDc_eq : (chainOf_19_P iv ⟨7, by omega⟩).Dcell = 116490258898219 := by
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
      · rw [show chainOf_19_P ⟨0, hiv⟩ ⟨0, hck⟩ = chain_19_P_i0_r4 from rfl]; dsimp only [chain_19_P_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (2747 / 4) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r4 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P ⟨0, hiv⟩ ⟨1, hck⟩ = chain_19_P_i0_r5 from rfl]; dsimp only [chain_19_P_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (55229 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r5 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P ⟨0, hiv⟩ ⟨2, hck⟩ = chain_19_P_i0_r6 from rfl]; dsimp only [chain_19_P_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (44261 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r6 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P ⟨0, hiv⟩ ⟨3, hck⟩ = chain_19_P_i0_r7 from rfl]; dsimp only [chain_19_P_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (35347 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r7 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P ⟨0, hiv⟩ ⟨4, hck⟩ = chain_19_P_i0_r8 from rfl]; dsimp only [chain_19_P_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2811 / 10) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r8 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P ⟨0, hiv⟩ ⟨5, hck⟩ = chain_19_P_i0_r9 from rfl]; dsimp only [chain_19_P_i0_r9]
        exact MultiRankShapeCert.schurW (by omega) (11127 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by
            have h := LonelyRunner.schur_H_nineteen_r9 u' hu0 hu
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P ⟨0, hiv⟩ ⟨6, hck⟩ = chain_19_P_i0_r10 from rfl]; dsimp only [chain_19_P_i0_r10]
        exact MultiRankShapeCert.schurW (by omega) (1277 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_19_r10_w1_2 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOf_19_P ⟨0, hiv⟩ ⟨7, hck⟩ = chain_19_P_i0_r11 from rfl]; dsimp only [chain_19_P_i0_r11]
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
        (by simpa [capsOf_19_P, caps_19_w19_2] using hRle) (by simpa [capsOf_19_P, caps_19_w19_2] using hcap_ne) s hs
      simpa [Whi_19_P] using h
  · intro iv _ c
    rcases iv with ⟨ivk, hiv⟩; rcases c with ⟨ck, hck⟩
    interval_cases ivk
    · interval_cases ck
      · exact chain_19_P_i0_r4_ok
      · exact chain_19_P_i0_r5_ok
      · exact chain_19_P_i0_r6_ok
      · exact chain_19_P_i0_r7_ok
      · exact chain_19_P_i0_r8_ok
      · exact chain_19_P_i0_r9_ok
      · exact chain_19_P_i0_r10_ok
      · exact chain_19_P_i0_r11_ok

end LonelyRunner.TwentyWCerts.TrackP
