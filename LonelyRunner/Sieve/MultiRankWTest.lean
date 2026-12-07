module

public import LonelyRunner.Sieve.FlagDispatch
public import LonelyRunner.Sieve.StagedCellsLow
public import LonelyRunner.Sieve.SchurShapeWCertsLow
public import LonelyRunner.Sieve.RelationCapsLow

@[expose] public section

/-!
# Concrete Multi-Rank (`r ≥ 1`) `W`-Sliced Verification & Instantiation (`n = 13`, `k = 14`)

End-to-end unconditional verification of the general-`n` multi-rank (`r ≥ 1`) relation-rank
partition and `W`-sliced cell-dispatch machinery in `FlagDispatch` (§8) on concrete `n = 13`
(`k = 14`) data, with ZERO `hcell₁`/`hcell₂`/`hcoloop` parameters, ZERO `sorry`, and ZERO
`native_decide`:

1. **`log_speedProd_lt_thirteen_multirank_W` (Prime-Free Multi-Rank `W`-Sliced Bound):**
   Instantiates `FlagDispatch.exists_dual_basis_of_oddDP` (`RelationRankLow.checkOddDP_thirteen`,
   ranks `r = 3..8`) + `FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat` across two
   `W`-intervals covering `[1/2, 13/2]`:
   - `[1/2, 2]`: `MultiRankShapeCert.schurW` using global `StagedCellsLow.schur_H_thirteen_r3..r8`;
   - `[2, 13/2]`: mixes `MultiRankShapeCert.directW` (`SchurShapeWCertsLow.directW_13_r3_w2_1`),
     `W_lo`-aware `MultiRankShapeCert.schurW` (`SchurShapeWCertsLow.schurWJensen_13_r4_w2_1`),
     and global `MultiRankShapeCert.schurW` (`r = 5..8`).
   All `12` `(interval, r)` cells use multi-step rational-radius `StageStepRat` transitions
   closed by `ParallelClosureCert.dmax` (`GcdShiftGen.dmaxTable 13`, `D = 1`, `Q = ∅`, completely
   prime-free) and sound `RppAllOKWRat 2` caps across all `0 ≤ s < j`.
   Proves `Real.log (speedProd v : ℝ) < 327` unconditionally for every primitive `n = 13`
   counterexample (strictly beating the previous prime-free Euclidean `339.79` and DualCap+V2
   `337.84` bounds by `> 10` nats).

2. **`exists_scCap13_dual_basis_of_counterexample` (Profile-Level Relation-Rank Partition):**
   Instantiates `FlagDispatch.exists_dual_basis_of_profile_partition` directly with
   `RelationCapsLow.scCap13` (`r_lo = 3`, `r_hi = 9`, `D_overflow = 13 ^ 9`) and
   `RelationCapsLow.rankR_det_le_scCap13`, discharging `1 ≤ R < 3` unconditionally via
   `FlagDispatch.exists_dual_basis_of_profile_partition_ge3` (zero `hno_small` boilerplate), plus
   `exists_scCap15_dual_basis_of_counterexample` (`n = 15, r = 4..9`) and
   `exists_scCap17_dual_basis_of_counterexample` (`n = 17, r = 4..11`) via
   `FlagDispatch.exists_dual_basis_of_profile_partition_ge4` (discharging `R ≤ 3` unconditionally
   for all `n ≥ 15` where `checkCapRowRange n 3 ... (fun _ _ => 0)` fails).

3. **`posInt_thirteen_multirank_W_of_primeDivs` (End-to-End Prime-Carrying Multi-Rank `PddWaste` Instantiation):**
   Instantiates `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` end-to-end on
   `n = 13` (`k = 14`, `D = 360360`, `52` primes `primesThirteenW_P52 = [109, 131..421]`,
   `ln(360360 · ∏ Q) = 300.39 > B_tgt = 300`), combining `exists_dual_basis_of_profile_partition_ge3`
   (`scCap13`, `r = 3..8` + overflow `r = 8, D = 13^8`), two-phase `B_prior = some 327`
   (from `log_speedProd_lt_thirteen_multirank_W`), `ParallelClosureCert.pdd` + `.dmax` across all
   `r = 3..8` cells, and mixed `MultiRankShapeCert.schurW` / `.directW`, with ZERO `hcell₁`/`hcell₂`/`hcoloop`.
-/

namespace LonelyRunner.MultiRankWTest

open scoped BigOperators Matrix
open LonelyRunner.FlagDispatch
open LonelyRunner.WeightedRounding
open LonelyRunner.SchurShapeW
open LonelyRunner.SchurShapeWCertsLow
open LonelyRunner.RppWSlice
open LonelyRunner.RelationCaps
open LonelyRunner.RelationCapsLow

/-! ## §1  Exact Rational `RppAllOKWRat 2` Caps and `12` Multi-Rank `WIntervalChainRat` Certs -/

/-- Prime-free upper bound target `B_mid = 327` for `n = 13` (`k = 14`). -/
def B_mid_thirteen_W : ℚ := 327

/-- Sound `RppAllOKWRat 2` caps for `n = 13`, `M = 64`, `W_hi = 2` (all `0 ≤ s < j`). -/
def capsPairs_13_i0 : List (ℕ × ℕ) :=
  [(7, 500), (11, 400), (41, 1000), (111, 2000), (73, 1000), (23, 250),
   (227, 2000), (277, 2000), (21, 125), (41, 200), (509, 2000), (0, 1)]

def caps_13_i0 : List ℚ := ratCapsToList capsPairs_13_i0

theorem caps_13_i0_ok : checkRatCapsNat 13 64 2 1 capsPairs_13_i0 = true := by
  decide +kernel

/-- Sound `RppAllOKWRat 2` caps for `n = 13`, `M = 64`, `W_hi = 13/2` (all `0 ≤ s < j`). -/
def capsPairs_13_i1 : List (ℕ × ℕ) :=
  [(7, 500), (11, 400), (41, 1000), (11, 200), (141, 2000), (7, 80),
   (213, 2000), (129, 1000), (313, 2000), (191, 1000), (477, 2000), (0, 1)]

def caps_13_i1 : List ℚ := ratCapsToList capsPairs_13_i1

theorem caps_13_i1_ok : checkRatCapsNat 13 64 13 2 capsPairs_13_i1 = true := by
  decide +kernel

def chain_13_i0_r3 : WIntervalChainRat := {
  r := 3,
  X := 608400 / 3031,
  Dcell := 81,
  W_lo := 1 / 2,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [3 / 25000, 223 / 500000, 19 / 20000, 1747 / 1000000, 3033 / 1000000, 259 / 50000, 8927 / 1000000, 15871 / 1000000, 14919 / 500000],
    B' := 33983 / 100,
    cert := { m := 679, r := 33 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 13731000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
        ds := [51 / 200000, 931 / 1000000, 621 / 500000, 207 / 125000, 2209 / 1000000, 259 / 50000, 8927 / 1000000, 15871 / 1000000, 14919 / 500000],
        B' := 33081 / 100,
        cert := { m := 661, r := 31 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 8), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 654, r := 0, t := 4 })
      ]
    },
    {
      lamPrev := 3429400000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
        ds := [163 / 250000, 87 / 100000, 1161 / 1000000, 387 / 250000, 129 / 62500, 259 / 50000, 8927 / 1000000, 15871 / 1000000, 14919 / 500000],
        B' := 32647 / 100,
        cert := { m := 652, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chain_13_i0_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_mid_thirteen_W none caps_13_i0 chain_13_i0_r3 = true := by
  decide +kernel

def chain_13_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 137363200 / 20417,
  Dcell := 2032,
  W_lo := 1 / 2,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [3 / 25000, 223 / 500000, 19 / 20000, 1747 / 1000000, 3033 / 1000000, 259 / 50000, 8927 / 1000000, 15871 / 1000000],
    B' := 33983 / 100,
    cert := { m := 679, r := 33 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 10278000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
        ds := [51 / 200000, 931 / 1000000, 621 / 500000, 207 / 125000, 2209 / 1000000, 259 / 50000, 8927 / 1000000, 15871 / 1000000],
        B' := 33081 / 100,
        cert := { m := 661, r := 31 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 8), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 654, r := 0, t := 4 })
      ]
    },
    {
      lamPrev := 2567000000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
        ds := [163 / 250000, 87 / 100000, 1161 / 1000000, 387 / 250000, 129 / 62500, 259 / 50000, 8927 / 1000000, 15871 / 1000000],
        B' := 32647 / 100,
        cert := { m := 652, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chain_13_i0_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_mid_thirteen_W none caps_13_i0 chain_13_i0_r4 = true := by
  decide +kernel

def chain_13_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 3211067600 / 7583,
  Dcell := 95002,
  W_lo := 1 / 2,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [3 / 25000, 223 / 500000, 19 / 20000, 1747 / 1000000, 3033 / 1000000, 259 / 50000, 8927 / 1000000],
    B' := 16991 / 50,
    cert := { m := 679, r := 16 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 7626000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14],
        ds := [9 / 31250, 463 / 500000, 247 / 200000, 1647 / 1000000, 2197 / 1000000, 259 / 50000, 8927 / 1000000],
        B' := 8254 / 25,
        cert := { m := 660, r := 8 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 8), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 654, r := 0, t := 4 })
      ]
    },
    {
      lamPrev := 1723900000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14],
        ds := [163 / 250000, 87 / 100000, 1161 / 1000000, 387 / 250000, 129 / 62500, 259 / 50000, 8927 / 1000000],
        B' := 16323 / 50,
        cert := { m := 652, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chain_13_i0_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_mid_thirteen_W none caps_13_i0 chain_13_i0_r5 = true := by
  decide +kernel

def chain_13_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 132911182300 / 2793,
  Dcell := 7864567,
  W_lo := 1 / 2,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [3 / 25000, 223 / 500000, 19 / 20000, 1747 / 1000000, 3033 / 1000000, 259 / 50000],
    B' := 8496 / 25,
    cert := { m := 679, r := 17 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 5635600000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56],
        ds := [9 / 25000, 183 / 200000, 1221 / 1000000, 407 / 250000, 2171 / 1000000, 259 / 50000],
        B' := 32903 / 100,
        cert := { m := 658, r := 3 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 8), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 654, r := 0, t := 4 })
      ]
    },
    {
      lamPrev := 1068100000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 21 / 1000, 7 / 250, 3 / 80, 5 / 126, 3 / 56],
        ds := [163 / 250000, 87 / 100000, 1161 / 1000000, 387 / 250000, 129 / 62500, 259 / 50000],
        B' := 8162 / 25,
        cert := { m := 652, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chain_13_i0_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_mid_thirteen_W none caps_13_i0 chain_13_i0_r6 = true := by
  decide +kernel

def chain_13_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 2630144617100 / 291,
  Dcell := 1089409013,
  W_lo := 1 / 2,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [3 / 25000, 223 / 500000, 19 / 20000, 1747 / 1000000, 3033 / 1000000],
    B' := 16987 / 50,
    cert := { m := 679, r := 12 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 4043800000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 1 / 50, 7 / 250, 3 / 80, 5 / 126],
        ds := [33 / 62500, 111 / 125000, 237 / 200000, 1581 / 1000000, 2109 / 1000000],
        B' := 1636 / 5,
        cert := { m := 654, r := 2 / 5, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 8), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 654, r := 0, t := 4 })
      ]
    },
    {
      lamPrev := 588060000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 51 / 2000, 61 / 2000, 3 / 80, 5 / 126],
        ds := [163 / 250000, 87 / 100000, 1161 / 1000000, 387 / 250000, 129 / 62500],
        B' := 16319 / 50,
        cert := { m := 652, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 8), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chain_13_i0_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_mid_thirteen_W none caps_13_i0 chain_13_i0_r7 = true := by
  decide +kernel

def chain_13_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 2918527994236400 / 979,
  Dcell := 259040946234,
  W_lo := 1 / 2,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [3 / 25000, 223 / 500000, 19 / 20000, 1747 / 1000000],
    B' := 16987 / 50,
    cert := { m := 679, r := 12 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 2916400000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 1 / 50, 7 / 250, 3 / 80],
        ds := [137 / 200000, 457 / 500000, 307 / 200000, 311 / 125000],
        B' := 15917 / 50,
        cert := { m := 636, r := 17 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 8), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 654, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chain_13_i0_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_mid_thirteen_W none caps_13_i0 chain_13_i0_r8 = true := by
  decide +kernel

def chain_13_i1_r3 : WIntervalChainRat := {
  r := 3,
  X := 342225 / 2584,
  Dcell := 81,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [3 / 25000, 223 / 500000, 19 / 20000, 1747 / 1000000, 3033 / 1000000, 259 / 50000, 8927 / 1000000, 15871 / 1000000, 14919 / 500000],
    B' := 33713 / 100,
    cert := { m := 674, r := 13 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 13731000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
        ds := [51 / 200000, 931 / 1000000, 621 / 500000, 207 / 125000, 2209 / 1000000, 259 / 50000, 8927 / 1000000, 15871 / 1000000, 14919 / 500000],
        B' := 32811 / 100,
        cert := { m := 656, r := 11 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 8), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 654, r := 0, t := 4 })
      ]
    },
    {
      lamPrev := 3429400000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
        ds := [163 / 250000, 87 / 100000, 1161 / 1000000, 387 / 250000, 129 / 62500, 259 / 50000, 8927 / 1000000, 15871 / 1000000, 14919 / 500000],
        B' := 32377 / 100,
        cert := { m := 647, r := 27 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chain_13_i1_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_mid_thirteen_W none caps_13_i1 chain_13_i1_r3 = true := by
  decide +kernel

def chain_13_i1_r4 : WIntervalChainRat := {
  r := 4,
  X := 68681600 / 11573,
  Dcell := 2032,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [3 / 25000, 223 / 500000, 19 / 20000, 1747 / 1000000, 3033 / 1000000, 259 / 50000, 8927 / 1000000, 15871 / 1000000],
    B' := 33901 / 100,
    cert := { m := 678, r := 1 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 10278000000000000000000000,
      nextRow := {
        Rs := [1 / 125, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
        ds := [51 / 200000, 931 / 1000000, 621 / 500000, 207 / 125000, 2209 / 1000000, 259 / 50000, 8927 / 1000000, 15871 / 1000000],
        B' := 330,
        cert := { m := 660, r := 0, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 8), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 654, r := 0, t := 4 })
      ]
    },
    {
      lamPrev := 2567000000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
        ds := [163 / 250000, 87 / 100000, 1161 / 1000000, 387 / 250000, 129 / 62500, 259 / 50000, 8927 / 1000000, 15871 / 1000000],
        B' := 6513 / 20,
        cert := { m := 651, r := 3 / 10, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chain_13_i1_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_mid_thirteen_W none caps_13_i1 chain_13_i1_r4 = true := by
  decide +kernel

def chain_13_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 3211067600 / 7583,
  Dcell := 95002,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [3 / 25000, 223 / 500000, 19 / 20000, 1747 / 1000000, 3033 / 1000000, 259 / 50000, 8927 / 1000000],
    B' := 16991 / 50,
    cert := { m := 679, r := 16 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 7626000000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14],
        ds := [9 / 31250, 463 / 500000, 247 / 200000, 1647 / 1000000, 2197 / 1000000, 259 / 50000, 8927 / 1000000],
        B' := 8254 / 25,
        cert := { m := 660, r := 8 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 8), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 654, r := 0, t := 4 })
      ]
    },
    {
      lamPrev := 1723900000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56, 1 / 14],
        ds := [163 / 250000, 87 / 100000, 1161 / 1000000, 387 / 250000, 129 / 62500, 259 / 50000, 8927 / 1000000],
        B' := 16323 / 50,
        cert := { m := 652, r := 23 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chain_13_i1_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_mid_thirteen_W none caps_13_i1 chain_13_i1_r5 = true := by
  decide +kernel

def chain_13_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 132911182300 / 2793,
  Dcell := 7864567,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [3 / 25000, 223 / 500000, 19 / 20000, 1747 / 1000000, 3033 / 1000000, 259 / 50000],
    B' := 8496 / 25,
    cert := { m := 679, r := 17 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 5635600000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 1 / 50, 7 / 250, 3 / 80, 5 / 126, 3 / 56],
        ds := [9 / 25000, 183 / 200000, 1221 / 1000000, 407 / 250000, 2171 / 1000000, 259 / 50000],
        B' := 32903 / 100,
        cert := { m := 658, r := 3 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 8), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 654, r := 0, t := 4 })
      ]
    },
    {
      lamPrev := 1068100000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 21 / 1000, 7 / 250, 3 / 80, 5 / 126, 3 / 56],
        ds := [163 / 250000, 87 / 100000, 1161 / 1000000, 387 / 250000, 129 / 62500, 259 / 50000],
        B' := 8162 / 25,
        cert := { m := 652, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chain_13_i1_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_mid_thirteen_W none caps_13_i1 chain_13_i1_r6 = true := by
  decide +kernel

def chain_13_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 2630144617100 / 291,
  Dcell := 1089409013,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [3 / 25000, 223 / 500000, 19 / 20000, 1747 / 1000000, 3033 / 1000000],
    B' := 16987 / 50,
    cert := { m := 679, r := 12 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 4043800000000000000000000,
      nextRow := {
        Rs := [23 / 2000, 1 / 50, 7 / 250, 3 / 80, 5 / 126],
        ds := [33 / 62500, 111 / 125000, 237 / 200000, 1581 / 1000000, 2109 / 1000000],
        B' := 1636 / 5,
        cert := { m := 654, r := 2 / 5, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 8), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 654, r := 0, t := 4 })
      ]
    },
    {
      lamPrev := 588060000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 51 / 2000, 61 / 2000, 3 / 80, 5 / 126],
        ds := [163 / 250000, 87 / 100000, 1161 / 1000000, 387 / 250000, 129 / 62500],
        B' := 16319 / 50,
        cert := { m := 652, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 8), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chain_13_i1_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_mid_thirteen_W none caps_13_i1 chain_13_i1_r7 = true := by
  decide +kernel

def chain_13_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 2918527994236400 / 979,
  Dcell := 259040946234,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [3 / 25000, 223 / 500000, 19 / 20000, 1747 / 1000000],
    B' := 16987 / 50,
    cert := { m := 679, r := 12 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 2916400000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 1 / 50, 7 / 250, 3 / 80],
        ds := [137 / 200000, 457 / 500000, 307 / 200000, 311 / 125000],
        B' := 15917 / 50,
        cert := { m := 636, r := 17 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 9), .dmax { m := 654, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 8), .dmax { m := 654, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 654, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chain_13_i1_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13 1 []
      B_mid_thirteen_W none caps_13_i1 chain_13_i1_r8 = true := by
  decide +kernel


/-! ## §2  Unconditional Prime-Free Multi-Rank `W`-Sliced Bound (`n = 13`, `r = 3..8`, `B_mid = 327`) -/

private def chainOfThirteenW (iv : Bool) (c : Fin 6) : WIntervalChainRat :=
  match iv, c.1 with
  | false, 0 => chain_13_i0_r3
  | false, 1 => chain_13_i0_r4
  | false, 2 => chain_13_i0_r5
  | false, 3 => chain_13_i0_r6
  | false, 4 => chain_13_i0_r7
  | false, _ => chain_13_i0_r8
  | true,  0 => chain_13_i1_r3
  | true,  1 => chain_13_i1_r4
  | true,  2 => chain_13_i1_r5
  | true,  3 => chain_13_i1_r6
  | true,  4 => chain_13_i1_r7
  | true,  _ => chain_13_i1_r8

private theorem checkDvdFacs_one : PddWaste.checkDvdFacs 1 [] = true := by
  decide +kernel

/-- **Unconditional Prime-Free Multi-Rank (`r = 3..8`) `W`-Sliced Log-Bound for `n = 13` (`k = 14`):**
Exercises the complete §8 `FlagDispatch` pipeline end-to-end on real `r ≥ 1` data:
- `FlagDispatch.exists_dual_basis_of_oddDP` + `RelationRankLow.checkOddDP_thirteen`,
- `MultiRankShapeCert.schurW` (both global `StagedCellsLow.schur_H_thirteen_r*` and `W_lo`-aware
  `SchurShapeWCertsLow.schurWJensen_13_r4_w2_1`),
- `MultiRankShapeCert.directW` (`W_lo`-aware `SchurShapeWCertsLow.directW_13_r3_w2_1`),
- Multi-step rational-radius `StageStepRat` transitions with `ParallelClosureCert.dmax`
  (`GcdShiftGen.dmaxTable 13`, `D = 1`, `Q = ∅`),
- Sound `RppAllOKWRat 2` caps across all `0 ≤ s < j`.

Proves `Real.log (speedProd v : ℝ) < 327` unconditionally (zero `hcell₁`/`hcell₂`/`hcoloop`). -/
theorem log_speedProd_lt_thirteen_multirank_W
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (v : Fin 13 → ℕ) (hv : IsCounterexample v) (hprim : IsPrimitive v) :
    Real.log (speedProd v : ℝ) < (B_mid_thirteen_W : ℝ) := by
  have hdual := FlagDispatch.exists_dual_basis_of_oddDP
    (n := 13) (maxR := 7) (by omega) (by omega) (by omega) (by omega)
    dmax13
    (fun s _ hle => by
      calc s ^ 8 ≤ 13 ^ 8 := Nat.pow_le_pow_left hle 8
        _ ≤ dmax13 8 := by decide)
    (d_num := 3097) (d_den := 1000) (by omega) (by omega)
    (by have h := rieszDelta_thirteen_ge; push_cast at h; exact h)
    checkOddDP_thirteen hprev hv
  obtain ⟨r, h, hr3, hr8, hh_li, hh_vZ, _, hdet⟩ := hdual
  refine FlagDispatch.log_lt_of_w_sliced_multirank_chains_rat (n := 13) (M := 64)
    (by omega) hprev v hv hprim
    (D := 1) (N_Q := 1) (Q := ∅) (facs := [])
    (tab := GcdShiftGen.dmaxTable 13) (Mn := StagedCellsLow.sharpM_13)
    (B_mid := B_mid_thirteen_W) (B_prior := none)
    (by omega) (by intro q hq; simp at hq) (by simp)
    checkDvdFacs_one (by simp)
    GcdShiftGen.checkDmaxTable_13_ok
    (fun x hx0 hx1 => by
      simpa [Staged.speedWeight, WeightedRounding.speedWeight] using
        StagedCellsLow.sharpM_13_bound x hx0 hx1)
    (fun _ h => by cases h)
    [false, true]
    (fun iv => if !iv then 1 / 2 else 2)
    (fun iv => if !iv then 2 else 13 / 2)
    (fun iv => if !iv then caps_13_i0 else caps_13_i1)
    (fun _ => Fin 6)
    chainOfThirteenW
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases hle : w ≤ 2
    · exact ⟨false, by simp, by norm_num; linarith, by norm_num; linarith⟩
    · exact ⟨true, by simp, by norm_num; linarith, by norm_num; linarith⟩
  · intro iv _ c
    rcases c with ⟨k, hk⟩
    cases iv <;> interval_cases k <;> exact ⟨rfl, rfl⟩
  · intro iv _
    have hr_idx : r - 3 < 6 := by omega
    have hcase : ∀ (c : Fin 6), r = c.1 + 3 →
        (chainOfThirteenW iv c).r = r ∧ (chainOfThirteenW iv c).Dcell = dmax13 r := by
      intro c hrc
      subst hrc
      fin_cases c <;> cases iv <;> decide
    let c : Fin 6 := ⟨r - 3, hr_idx⟩
    have hrc : r = c.1 + 3 := by dsimp [c]; omega
    rcases hcase c hrc with ⟨hr_eq, hDc_eq⟩
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · exact fun a => h (Fin.cast hr_eq a)
    · exact hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq)
    · intro a; exact hh_vZ (Fin.cast hr_eq a)
    · rw [hDc_eq]
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (a : Fin r') (s : Fin 13) =>
              (h (Fin.cast heq a) s : ℝ)) *
            (Matrix.of fun (a : Fin r') (s : Fin 13) =>
              (h (Fin.cast heq a) s : ℝ))ᵀ).det =
          ((Matrix.of fun (a : Fin r) (s : Fin 13) => (h a s : ℝ)) *
            (Matrix.of fun (a : Fin r) (s : Fin 13) => (h a s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]; exact hdet
  · intro iv _ c
    rcases c with ⟨k, hk⟩
    cases iv
    · interval_cases k
      · rw [show chainOfThirteenW false ⟨0, hk⟩ = chain_13_i0_r3 from rfl]; dsimp only [chain_13_i0_r3]
        exact MultiRankShapeCert.schurW (by omega) (27279 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r3 u' hu0 hu)
      · rw [show chainOfThirteenW false ⟨1, hk⟩ = chain_13_i0_r4 from rfl]; dsimp only [chain_13_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (20417 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r4 u' hu0 hu)
      · rw [show chainOfThirteenW false ⟨2, hk⟩ = chain_13_i0_r5 from rfl]; dsimp only [chain_13_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r5 u' hu0 hu)
      · rw [show chainOfThirteenW false ⟨3, hk⟩ = chain_13_i0_r6 from rfl]; dsimp only [chain_13_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r6 u' hu0 hu)
      · rw [show chainOfThirteenW false ⟨4, hk⟩ = chain_13_i0_r7 from rfl]; dsimp only [chain_13_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r7 u' hu0 hu)
      · rw [show chainOfThirteenW false ⟨5, hk⟩ = chain_13_i0_r8 from rfl]; dsimp only [chain_13_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r8 u' hu0 hu)
    · interval_cases k
      · rw [show chainOfThirteenW true ⟨0, hk⟩ = chain_13_i1_r3 from rfl]; dsimp only [chain_13_i1_r3]
        exact MultiRankShapeCert.directW (by omega) (10336 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := directW_13_r3_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOfThirteenW true ⟨1, hk⟩ = chain_13_i1_r4 from rfl]; dsimp only [chain_13_i1_r4]
        exact MultiRankShapeCert.schurW (by omega) (11573 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_13_r4_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOfThirteenW true ⟨2, hk⟩ = chain_13_i1_r5 from rfl]; dsimp only [chain_13_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r5 u' hu0 hu)
      · rw [show chainOfThirteenW true ⟨3, hk⟩ = chain_13_i1_r6 from rfl]; dsimp only [chain_13_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r6 u' hu0 hu)
      · rw [show chainOfThirteenW true ⟨4, hk⟩ = chain_13_i1_r7 from rfl]; dsimp only [chain_13_i1_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r7 u' hu0 hu)
      · rw [show chainOfThirteenW true ⟨5, hk⟩ = chain_13_i1_r8 from rfl]; dsimp only [chain_13_i1_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r8 u' hu0 hu)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    cases iv
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_13_i0_ok j hj1 hjle R hR0
        (by simpa [caps_13_i0] using hRle) (by simpa [caps_13_i0] using hcap_ne) s hs
      simpa using h
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_13_i1_ok j hj1 hjle R hR0
        (by simpa [caps_13_i1] using hRle) (by simpa [caps_13_i1] using hcap_ne) s hs
      simpa using h
  · intro iv _ c
    cases iv
    · fin_cases c
      · exact chain_13_i0_r3_ok
      · exact chain_13_i0_r4_ok
      · exact chain_13_i0_r5_ok
      · exact chain_13_i0_r6_ok
      · exact chain_13_i0_r7_ok
      · exact chain_13_i0_r8_ok
    · fin_cases c
      · exact chain_13_i1_r3_ok
      · exact chain_13_i1_r4_ok
      · exact chain_13_i1_r5_ok
      · exact chain_13_i1_r6_ok
      · exact chain_13_i1_r7_ok
      · exact chain_13_i1_r8_ok

/-! ## §3  Unconditional Profile-Level Relation-Rank Partitions (`scCap13`, `scCap15`, `scCap17`) -/

/-- **Unconditional Profile-Level Relation-Rank Partition for `n = 13` (`scCap13`, `r = 3..9`):**
Instantiates `FlagDispatch.exists_dual_basis_of_profile_partition_ge3` directly with
`RelationCapsLow.rankR_det_le_scCap13` (ZERO `hno_small` or `checkCapRowRange` boilerplate!). -/
theorem exists_scCap13_dual_basis_of_counterexample
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 13 → ℕ} (hv : IsCounterexample v) :
    (∃ (r a : ℕ) (S : Finset (Fin 13)) (h : Fin r → Fin 13 → ℤ),
      3 ≤ r ∧ r ≤ 9 ∧ r + 1 ≤ a ∧ a ≤ 13 ∧ S.card = a ∧ 0 < scCap13 r a ∧
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r, ∑ s : Fin 13, h k s * (v s : ℤ) = 0) ∧
      (∀ k : Fin r, ∑ s : Fin 13, (h k s : ℝ) * (v s : ℝ) = 0) ∧
      (∀ (k : Fin r) (s : Fin 13), s ∉ S → h k s = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (scCap13 r a : ℝ)) ∨
    (∃ (h : Fin 9 → Fin 13 → ℤ),
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin 9, ∑ s : Fin 13, h k s * (v s : ℤ) = 0) ∧
      (∀ k : Fin 9, ∑ s : Fin 13, (h k s : ℝ) * (v s : ℝ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ ((13 ^ 9 : ℕ) : ℝ)) := by
  have hδ3 : (3 : ℝ) ≤ rieszDelta 13 := by
    have h := rieszDelta_thirteen_ge; push_cast at h; linarith
  refine FlagDispatch.exists_dual_basis_of_profile_partition_ge3
    (n := 13) (r_hi := 9) (by omega) hδ3
    scCap13 (13 ^ 9) (by decide) hprev hv ?_
  intro r a hr3 hr9 hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full
  obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap13 hr3 hr9 hra ha
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  exact ⟨b, hb_li, hb_v, hb_det⟩

/-- **Unconditional Profile-Level Relation-Rank Partition for `n = 15` (`scCap15`, `r = 4..9`):**
Instantiates `FlagDispatch.exists_dual_basis_of_profile_partition_ge4` directly with
`RelationCapsLow.rankR_det_le_scCap15` — discharging `R ∈ {1, 2, 3}` unconditionally via
`no_greedy_odd_rank_le_two` + `no_greedy_odd_rank_three` (handling `[3,3,3]` and `[3,3,5]` where
`checkCapRowRange 15 3 5138 1000 (fun _ _ => 0)` fails!). -/
theorem exists_scCap15_dual_basis_of_counterexample
    (hprev : ∀ m < 15, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 15 → ℕ} (hv : IsCounterexample v) :
    (∃ (r a : ℕ) (S : Finset (Fin 15)) (h : Fin r → Fin 15 → ℤ),
      4 ≤ r ∧ r ≤ 9 ∧ r + 1 ≤ a ∧ a ≤ 15 ∧ S.card = a ∧ 0 < scCap15 r a ∧
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r, ∑ s : Fin 15, h k s * (v s : ℤ) = 0) ∧
      (∀ k : Fin r, ∑ s : Fin 15, (h k s : ℝ) * (v s : ℝ) = 0) ∧
      (∀ (k : Fin r) (s : Fin 15), s ∉ S → h k s = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (scCap15 r a : ℝ)) ∨
    (∃ (h : Fin 9 → Fin 15 → ℤ),
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin 9, ∑ s : Fin 15, h k s * (v s : ℤ) = 0) ∧
      (∀ k : Fin 9, ∑ s : Fin 15, (h k s : ℝ) * (v s : ℝ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ ((15 ^ 9 : ℕ) : ℝ)) := by
  have hδ : (14 : ℝ) / 3 ≤ rieszDelta 15 := by
    have h := rieszDelta_fifteen_ge; push_cast at h; linarith
  refine FlagDispatch.exists_dual_basis_of_profile_partition_ge4
    (n := 15) (r_hi := 9) (by omega) hδ
    scCap15 (15 ^ 9) (by decide) hprev hv ?_
  intro r a hr4 hr9 hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full
  obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap15 hr4 hr9 hra ha
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  exact ⟨b, hb_li, hb_v, hb_det⟩

/-- **Unconditional Profile-Level Relation-Rank Partition for `n = 17` (`k = 18`, `scCap17`, `r = 4..11`):**
Instantiates `FlagDispatch.exists_dual_basis_of_profile_partition_ge4` directly with
`RelationCaps.rankR_det_le_scCap17` (zero `hno_small` boilerplate; the exact same 12-line template
works verbatim for `scCap16`, `scCap18`, `scCap19`, and `scCap20`!). -/
theorem exists_scCap17_dual_basis_of_counterexample
    (hprev : ∀ m < 17, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {v : Fin 17 → ℕ} (hv : IsCounterexample v) :
    (∃ (r a : ℕ) (S : Finset (Fin 17)) (h : Fin r → Fin 17 → ℤ),
      4 ≤ r ∧ r ≤ 11 ∧ r + 1 ≤ a ∧ a ≤ 17 ∧ S.card = a ∧ 0 < scCap17 r a ∧
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin r, ∑ s : Fin 17, h k s * (v s : ℤ) = 0) ∧
      (∀ k : Fin r, ∑ s : Fin 17, (h k s : ℝ) * (v s : ℝ) = 0) ∧
      (∀ (k : Fin r) (s : Fin 17), s ∉ S → h k s = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ (scCap17 r a : ℝ)) ∨
    (∃ (h : Fin 11 → Fin 17 → ℤ),
      LinearIndependent ℝ (fun k s => (h k s : ℝ)) ∧
      (∀ k : Fin 11, ∑ s : Fin 17, h k s * (v s : ℤ) = 0) ∧
      (∀ k : Fin 11, ∑ s : Fin 17, (h k s : ℝ) * (v s : ℝ) = 0) ∧
      ((Matrix.of fun k s => (h k s : ℝ)) *
        (Matrix.of fun k s => (h k s : ℝ))ᵀ).det ≤ ((17 ^ 11 : ℕ) : ℝ)) := by
  have hδ : (14 : ℝ) / 3 ≤ rieszDelta 17 := by
    have h := rieszDelta_seventeen_ge; push_cast at h; linarith
  refine FlagDispatch.exists_dual_basis_of_profile_partition_ge4
    (n := 17) (r_hi := 11) (by omega) hδ
    scCap17 (17 ^ 11) (by decide) hprev hv ?_
  intro r a hr4 hr11 hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full
  obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap17 hr4 hr11 hra ha
    hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
  exact ⟨b, hb_li, hb_v, hb_det⟩

/-! ## §4  End-to-End Prime-Carrying `lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` Instantiation (`n = 13`, `52p`, `scCap13` + `PddWaste` + `B_prior = some 327`) -/

/-- Prime-power factorization of `D = baseLcm 13 = 360360`. -/
def facsBase13 : List (ℕ × ℕ) := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]

theorem checkDvdFacs_360360 : PddWaste.checkDvdFacs 360360 facsBase13 = true := by
  decide +kernel

/-- Target `B_tgt = 300 < 300.39 = ln(360360 · ∏ primesThirteenW_P52)` for `n = 13` (`k = 14`). -/
def B_tgt_thirteen_P52 : ℚ := 300

/-- `52` primes `[109, 131..421]` for `k = 14` (`n = 13`) multi-rank `W`-sliced Track P test. -/
def primesThirteenW_P52 : List ℕ := [
  109, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293,
  307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
  401, 409, 419, 421
]

def NQ_thirteen_P52 : ℕ :=
  79897414576296088781473433278086980676295073744524862708343972110498963199439213939461215371775150680733278617244173504726787

def modulusThirteenW_P52 : ℕ :=
  28791832316714058553291766416091424356509692774576979525578833789739406378549915135224243571372893299309044282510110364163344963320

theorem primesThirteenW_P52_primeCert_ok :
    StagedCells.checkPrimeCert 360360 B_tgt_thirteen_P52 primesThirteenW_P52
      300 0 0 1 modulusThirteenW_P52 = true := by
  decide +kernel

def chainP52_13_i0_r3 : WIntervalChainRat := {
  r := 3,
  X := 608400 / 3031,
  Dcell := 81,
  W_lo := 1 / 2,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [3 / 25000, 89 / 200000, 19 / 20000, 349 / 200000, 303 / 100000, 207 / 40000, 8919 / 1000000, 15857 / 1000000, 29811 / 1000000],
    B' := 6797 / 20,
    cert := { m := 679, r := 7 / 10, t := 6 }
  },
  steps := [
    {
      lamPrev := 13841000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 1 / 25, 109 / 2000, 67 / 1000, 181 / 2000, 2 / 21, 9 / 70],
        ds := [3 / 25000, 607 / 1000000, 601 / 250000, 163 / 50000, 921 / 200000, 307 / 50000, 8187 / 1000000, 10917 / 1000000, 29811 / 1000000],
        B' := 32689 / 100,
        cert := { m := 653, r := 39 / 50, t := 6 }
      },
      closures := [
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 9), .pdd (693 / 5) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((4, 8), .pdd (5607 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((5, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((5, 8), .pdd (5607 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((6, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((6, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((7, 5), .pdd (384061 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((7, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1)
      ]
    },
    {
      lamPrev := 1883500000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 33 / 2000, 71 / 2000, 101 / 2000, 67 / 1000, 181 / 2000, 181 / 2000, 233 / 2000, 9 / 70],
        ds := [3 / 25000, 967 / 1000000, 3281 / 1000000, 7 / 1600, 2917 / 500000, 7779 / 1000000, 2593 / 250000, 14283 / 1000000, 4761 / 250000],
        B' := 7912 / 25,
        cert := { m := 632, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 10), .pdd (1583 / 20) { m := 653, r := 39 / 50, t := 6 } 327 1 11 100),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 8), .pdd (5519 / 20) { m := 653, r := 39 / 50, t := 6 } 327 1 11 100),
        ((3, 9), .pdd (1367 / 10) { m := 653, r := 39 / 50, t := 6 } 327 1 11 100),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 7), .pdd (7041 / 10) { m := 653, r := 39 / 50, t := 6 } 327 1 11 100),
        ((4, 8), .pdd (5519 / 20) { m := 653, r := 39 / 50, t := 6 } 327 1 11 100),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 6), .pdd (52261 / 20) { m := 653, r := 39 / 50, t := 6 } 327 1 11 100),
        ((5, 7), .pdd (7041 / 10) { m := 653, r := 39 / 50, t := 6 } 327 1 11 100),
        ((5, 8), .pdd (5519 / 20) { m := 653, r := 39 / 50, t := 6 } 327 1 11 100),
        ((6, 5), .pdd (373643 / 20) { m := 653, r := 39 / 50, t := 6 } 327 1 11 100),
        ((6, 6), .pdd (52261 / 20) { m := 653, r := 39 / 50, t := 6 } 327 1 11 100),
        ((6, 7), .pdd (7041 / 10) { m := 653, r := 39 / 50, t := 6 } 327 1 11 100),
        ((8, 4), .pdd (9914369 / 20) { m := 653, r := 39 / 50, t := 6 } 327 1 11 100),
        ((8, 5), .pdd (373643 / 20) { m := 653, r := 39 / 50, t := 6 } 327 1 11 100)
      ]
    },
    {
      lamPrev := 379810000000000000000000,
      nextRow := {
        Rs := [1 / 125, 41 / 2000, 41 / 1000, 111 / 2000, 73 / 1000, 181 / 2000, 227 / 2000, 63 / 500, 259 / 2000],
        ds := [51 / 200000, 1423 / 1000000, 1677 / 500000, 4473 / 1000000, 1491 / 250000, 497 / 62500, 10603 / 1000000, 7069 / 500000, 18851 / 1000000],
        B' := 7712 / 25,
        cert := { m := 616, r := 24 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 9), .pdd (149 / 4) { m := 632, r := 24 / 25, t := 6 } 317 2 26 100),
        ((2, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 7), .pdd (621 / 5) { m := 632, r := 24 / 25, t := 6 } 317 4 13 100),
        ((3, 8), .pdd (312 / 5) { m := 632, r := 24 / 25, t := 6 } 317 4 13 100),
        ((3, 9), .pdd (149 / 4) { m := 632, r := 24 / 25, t := 6 } 317 2 26 100),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 6), .pdd (1629 / 5) { m := 632, r := 24 / 25, t := 6 } 317 4 13 100),
        ((4, 7), .pdd (621 / 5) { m := 632, r := 24 / 25, t := 6 } 317 4 13 100),
        ((4, 8), .pdd (312 / 5) { m := 632, r := 24 / 25, t := 6 } 317 4 13 100),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 5), .pdd (27683 / 20) { m := 632, r := 24 / 25, t := 6 } 317 4 13 100),
        ((5, 6), .pdd (1629 / 5) { m := 632, r := 24 / 25, t := 6 } 317 4 13 100),
        ((5, 7), .pdd (621 / 5) { m := 632, r := 24 / 25, t := 6 } 317 4 13 100),
        ((5, 8), .dmax { m := 600, r := 0, t := 4 }),
        ((7, 4), .pdd (154253 / 10) { m := 632, r := 24 / 25, t := 6 } 317 4 13 100),
        ((7, 5), .pdd (27683 / 20) { m := 632, r := 24 / 25, t := 6 } 317 4 13 100),
        ((7, 6), .pdd (1629 / 5) { m := 632, r := 24 / 25, t := 6 } 317 4 13 100),
        ((8, 4), .pdd (154253 / 10) { m := 632, r := 24 / 25, t := 6 } 317 4 13 100),
        ((8, 5), .pdd (27683 / 20) { m := 632, r := 24 / 25, t := 6 } 317 4 13 100),
        ((9, 3), .pdd (13546741 / 10) { m := 632, r := 24 / 25, t := 6 } 317 4 13 100),
        ((9, 4), .pdd (154253 / 10) { m := 632, r := 24 / 25, t := 6 } 317 4 13 100)
      ]
    },
    {
      lamPrev := 111030000000000000000000,
      nextRow := {
        Rs := [19 / 2000, 11 / 400, 41 / 1000, 111 / 2000, 73 / 1000, 23 / 250, 227 / 2000, 277 / 2000, 21 / 125],
        ds := [9 / 25000, 2661 / 1000000, 739 / 200000, 5591 / 1000000, 4493 / 500000, 12527 / 1000000, 3531 / 200000, 12587 / 500000, 3613 / 100000],
        B' := 14159 / 50,
        cert := { m := 566, r := 9 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 9), .pdd (137 / 10) { m := 616, r := 24 / 25, t := 6 } 309 2 26 100),
        ((2, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((6, 4), .pdd (21437 / 20) { m := 616, r := 24 / 25, t := 6 } 309 4 13 100),
        ((6, 5), .pdd (3747 / 20) { m := 616, r := 24 / 25, t := 6 } 309 4 13 100),
        ((6, 6), .pdd (329 / 5) { m := 616, r := 24 / 25, t := 6 } 309 4 13 100),
        ((6, 7), .pdd (131 / 4) { m := 616, r := 24 / 25, t := 6 } 309 4 13 100),
        ((8, 3), .pdd (99247 / 4) { m := 616, r := 24 / 25, t := 6 } 309 4 13 100),
        ((8, 4), .pdd (21437 / 20) { m := 616, r := 24 / 25, t := 6 } 309 4 13 100),
        ((8, 5), .pdd (3747 / 20) { m := 616, r := 24 / 25, t := 6 } 309 4 13 100),
        ((9, 3), .pdd (99247 / 4) { m := 616, r := 24 / 25, t := 6 } 309 4 13 100),
        ((9, 4), .pdd (21437 / 20) { m := 616, r := 24 / 25, t := 6 } 309 4 13 100)
      ]
    }
  ]
}

theorem chainP52_13_i0_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13
      NQ_thirteen_P52 facsBase13 B_tgt_thirteen_P52 (some B_mid_thirteen_W) caps_13_i0 chainP52_13_i0_r3 = true := by
  decide +kernel

def chainP52_13_i0_r4 : WIntervalChainRat := {
  r := 4,
  X := 73616400 / 20417,
  Dcell := 1089,
  W_lo := 1 / 2,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [3 / 25000, 89 / 200000, 19 / 20000, 349 / 200000, 303 / 100000, 207 / 40000, 8919 / 1000000, 15857 / 1000000],
    B' := 33579 / 100,
    cert := { m := 671, r := 29 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 5547300000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 87 / 2000, 119 / 2000, 67 / 1000, 181 / 2000, 2 / 21],
        ds := [3 / 25000, 607 / 1000000, 601 / 250000, 1717 / 500000, 4579 / 1000000, 3053 / 500000, 4071 / 500000, 1357 / 125000],
        B' := 32263 / 100,
        cert := { m := 645, r := 13 / 50, t := 6 }
      },
      closures := [
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 9), .pdd (693 / 5) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((4, 8), .pdd (5607 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((5, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((5, 8), .pdd (5607 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((6, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((6, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((7, 5), .pdd (384061 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((7, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1)
      ]
    },
    {
      lamPrev := 732820000000000000000000,
      nextRow := {
        Rs := [1 / 125, 1 / 50, 3 / 80, 101 / 2000, 67 / 1000, 181 / 2000, 37 / 400, 63 / 500],
        ds := [51 / 200000, 671 / 500000, 169 / 50000, 4507 / 1000000, 601 / 100000, 4007 / 500000, 5343 / 500000, 29249 / 1000000],
        B' := 5937 / 20,
        cert := { m := 593, r := 7 / 10, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 8), .pdd (3003 / 20) { m := 645, r := 13 / 50, t := 6 } 323 2 18 100),
        ((3, 9), .pdd (803 / 10) { m := 645, r := 13 / 50, t := 6 } 323 2 18 100),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 7), .pdd (1731 / 5) { m := 645, r := 13 / 50, t := 6 } 323 2 18 100),
        ((4, 8), .pdd (3003 / 20) { m := 645, r := 13 / 50, t := 6 } 323 2 18 100),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 6), .pdd (22293 / 20) { m := 645, r := 13 / 50, t := 6 } 323 2 18 100),
        ((5, 7), .pdd (1731 / 5) { m := 645, r := 13 / 50, t := 6 } 323 2 18 100),
        ((5, 8), .pdd (3003 / 20) { m := 645, r := 13 / 50, t := 6 } 323 2 18 100),
        ((6, 5), .pdd (25761 / 4) { m := 645, r := 13 / 50, t := 6 } 323 2 18 100),
        ((6, 6), .pdd (22293 / 20) { m := 645, r := 13 / 50, t := 6 } 323 2 18 100),
        ((6, 7), .pdd (1731 / 5) { m := 645, r := 13 / 50, t := 6 } 323 2 18 100),
        ((7, 4), .pdd (1198221 / 10) { m := 645, r := 13 / 50, t := 6 } 323 2 18 100),
        ((7, 5), .pdd (25761 / 4) { m := 645, r := 13 / 50, t := 6 } 323 2 18 100),
        ((7, 6), .pdd (22293 / 20) { m := 645, r := 13 / 50, t := 6 } 323 2 18 100),
        ((8, 4), .pdd (1198221 / 10) { m := 645, r := 13 / 50, t := 6 } 323 2 18 100),
        ((8, 5), .pdd (25761 / 4) { m := 645, r := 13 / 50, t := 6 } 323 2 18 100)
      ]
    }
  ]
}

theorem chainP52_13_i0_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13
      NQ_thirteen_P52 facsBase13 B_tgt_thirteen_P52 (some B_mid_thirteen_W) caps_13_i0 chainP52_13_i0_r4 = true := by
  decide +kernel

def chainP52_13_i0_r5 : WIntervalChainRat := {
  r := 5,
  X := 478506600 / 7583,
  Dcell := 14157,
  W_lo := 1 / 2,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [3 / 25000, 89 / 200000, 19 / 20000, 349 / 200000, 303 / 100000, 207 / 40000, 8919 / 1000000],
    B' := 16373 / 50,
    cert := { m := 654, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1143600000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 37 / 2000, 73 / 2000, 101 / 2000, 67 / 1000, 81 / 1000, 181 / 2000],
        ds := [39 / 200000, 1171 / 1000000, 813 / 250000, 271 / 62500, 2891 / 500000, 771 / 100000, 257 / 25000],
        B' := 14819 / 50,
        cert := { m := 592, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 10), .pdd (1603 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 8), .pdd (5607 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((3, 9), .pdd (693 / 5) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((4, 8), .pdd (5607 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((5, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((5, 8), .pdd (5607 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((6, 5), .pdd (384061 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((6, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((6, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((7, 5), .pdd (384061 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((7, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1)
      ]
    }
  ]
}

theorem chainP52_13_i0_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13
      NQ_thirteen_P52 facsBase13 B_tgt_thirteen_P52 (some B_mid_thirteen_W) caps_13_i0 chainP52_13_i0_r5 = true := by
  decide +kernel

def chainP52_13_i0_r6 : WIntervalChainRat := {
  r := 6,
  X := 877262100 / 931,
  Dcell := 155727,
  W_lo := 1 / 2,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [3 / 25000, 89 / 200000, 19 / 20000, 349 / 200000, 303 / 100000, 207 / 40000],
    B' := 7859 / 25,
    cert := { m := 628, r := 18 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 112190000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 11 / 400, 41 / 1000, 111 / 2000, 73 / 1000, 181 / 2000],
        ds := [9 / 31250, 2733 / 1000000, 739 / 200000, 5591 / 1000000, 8751 / 1000000, 2917 / 250000],
        B' := 26829 / 100,
        cert := { m := 536, r := 29 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 9), .pdd (571 / 20) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((2, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 7), .pdd (349 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((3, 8), .pdd (461 / 10) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((3, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 6), .pdd (853 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((4, 7), .pdd (349 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((4, 8), .pdd (461 / 10) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 5), .pdd (3259 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((5, 6), .pdd (853 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((5, 7), .pdd (349 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((5, 8), .dmax { m := 600, r := 0, t := 4 }),
        ((6, 5), .pdd (3259 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((6, 6), .pdd (853 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((6, 7), .pdd (349 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100)
      ]
    }
  ]
}

theorem chainP52_13_i0_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13
      NQ_thirteen_P52 facsBase13 B_tgt_thirteen_P52 (some B_mid_thirteen_W) caps_13_i0 chainP52_13_i0_r6 = true := by
  decide +kernel

def chainP52_13_i0_r7 : WIntervalChainRat := {
  r := 7,
  X := 14968921500 / 679,
  Dcell := 2657205,
  W_lo := 1 / 2,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [3 / 25000, 89 / 200000, 19 / 20000, 349 / 200000, 303 / 100000],
    B' := 30063 / 100,
    cert := { m := 601, r := 13 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 9906600000000000000000,
      nextRow := {
        Rs := [27 / 2000, 11 / 400, 41 / 1000, 111 / 2000, 73 / 1000],
        ds := [91 / 125000, 2293 / 1000000, 739 / 200000, 5591 / 1000000, 4493 / 500000],
        B' := 25479 / 100,
        cert := { m := 509, r := 29 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 9), .pdd (103 / 20) { m := 601, r := 13 / 50, t := 6 } 301 1 37 100),
        ((2, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 7), .pdd (177 / 20) { m := 601, r := 13 / 50, t := 6 } 301 2 18 100),
        ((3, 8), .pdd (13 / 2) { m := 601, r := 13 / 50, t := 6 } 301 1 37 100),
        ((3, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 6), .pdd (137 / 10) { m := 601, r := 13 / 50, t := 6 } 301 1 37 100),
        ((4, 7), .pdd (177 / 20) { m := 601, r := 13 / 50, t := 6 } 301 2 18 100),
        ((4, 8), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 5), .pdd (527 / 20) { m := 601, r := 13 / 50, t := 6 } 301 2 18 100),
        ((5, 6), .pdd (137 / 10) { m := 601, r := 13 / 50, t := 6 } 301 1 37 100),
        ((5, 7), .pdd (177 / 20) { m := 601, r := 13 / 50, t := 6 } 301 2 18 100),
        ((5, 8), .dmax { m := 600, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chainP52_13_i0_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13
      NQ_thirteen_P52 facsBase13 B_tgt_thirteen_P52 (some B_mid_thirteen_W) caps_13_i0 chainP52_13_i0_r7 = true := by
  decide +kernel

def chainP52_13_i0_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 1 / 2,
  W_hi := 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [3 / 25000, 89 / 200000, 19 / 20000, 349 / 200000],
    B' := 30229 / 100,
    cert := { m := 604, r := 29 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 9214900000000000000000,
      nextRow := {
        Rs := [27 / 2000, 11 / 400, 41 / 1000, 111 / 2000],
        ds := [91 / 125000, 2293 / 1000000, 739 / 200000, 5591 / 1000000],
        B' := 6588 / 25,
        cert := { m := 527, r := 1 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 9), .pdd (127 / 20) { m := 604, r := 29 / 50, t := 6 } 303 4 17 100),
        ((2, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 7), .pdd (117 / 10) { m := 604, r := 29 / 50, t := 6 } 303 4 177 1000),
        ((3, 8), .pdd (33 / 4) { m := 604, r := 29 / 50, t := 6 } 303 4 177 1000),
        ((3, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 6), .pdd (191 / 10) { m := 604, r := 29 / 50, t := 6 } 303 8 88 1000),
        ((4, 7), .pdd (117 / 10) { m := 604, r := 29 / 50, t := 6 } 303 4 177 1000),
        ((4, 8), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chainP52_13_i0_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13
      NQ_thirteen_P52 facsBase13 B_tgt_thirteen_P52 (some B_mid_thirteen_W) caps_13_i0 chainP52_13_i0_r8 = true := by
  decide +kernel

def chainP52_13_i1_r3 : WIntervalChainRat := {
  r := 3,
  X := 342225 / 2584,
  Dcell := 81,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21, 9 / 70],
    ds := [3 / 25000, 89 / 200000, 19 / 20000, 349 / 200000, 303 / 100000, 207 / 40000, 8919 / 1000000, 15857 / 1000000, 29811 / 1000000],
    B' := 6743 / 20,
    cert := { m := 674, r := 3 / 10, t := 6 }
  },
  steps := [
    {
      lamPrev := 13841000000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 1 / 25, 109 / 2000, 67 / 1000, 181 / 2000, 2 / 21, 9 / 70],
        ds := [3 / 25000, 607 / 1000000, 601 / 250000, 163 / 50000, 921 / 200000, 307 / 50000, 8187 / 1000000, 10917 / 1000000, 29811 / 1000000],
        B' := 16209 / 50,
        cert := { m := 648, r := 9 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 9), .pdd (693 / 5) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((4, 8), .pdd (5607 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((5, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((5, 8), .pdd (5607 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((6, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((6, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((7, 5), .pdd (384061 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((7, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1)
      ]
    },
    {
      lamPrev := 1883500000000000000000000,
      nextRow := {
        Rs := [11 / 2000, 33 / 2000, 73 / 2000, 101 / 2000, 67 / 1000, 7 / 80, 181 / 2000, 239 / 2000, 9 / 70],
        ds := [3 / 25000, 967 / 1000000, 3281 / 1000000, 7 / 1600, 2917 / 500000, 7779 / 1000000, 2593 / 250000, 14283 / 1000000, 4761 / 250000],
        B' := 15689 / 50,
        cert := { m := 627, r := 14 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 10), .pdd (293 / 5) { m := 648, r := 9 / 25, t := 6 } 325 8 102 1000),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 8), .pdd (937 / 5) { m := 648, r := 9 / 25, t := 6 } 325 8 102 1000),
        ((3, 9), .pdd (1949 / 20) { m := 648, r := 9 / 25, t := 6 } 325 8 102 1000),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 7), .pdd (2241 / 5) { m := 648, r := 9 / 25, t := 6 } 325 8 102 1000),
        ((4, 8), .pdd (937 / 5) { m := 648, r := 9 / 25, t := 6 } 325 8 102 1000),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 6), .pdd (15197 / 10) { m := 648, r := 9 / 25, t := 6 } 325 8 102 1000),
        ((5, 7), .pdd (2241 / 5) { m := 648, r := 9 / 25, t := 6 } 325 8 102 1000),
        ((5, 8), .pdd (937 / 5) { m := 648, r := 9 / 25, t := 6 } 325 8 102 1000),
        ((6, 5), .pdd (47442 / 5) { m := 648, r := 9 / 25, t := 6 } 325 8 102 1000),
        ((6, 6), .pdd (15197 / 10) { m := 648, r := 9 / 25, t := 6 } 325 8 102 1000),
        ((6, 7), .pdd (2241 / 5) { m := 648, r := 9 / 25, t := 6 } 325 8 102 1000),
        ((8, 4), .pdd (1004367 / 5) { m := 648, r := 9 / 25, t := 6 } 325 8 102 1000),
        ((8, 5), .pdd (47442 / 5) { m := 648, r := 9 / 25, t := 6 } 325 8 102 1000)
      ]
    },
    {
      lamPrev := 379810000000000000000000,
      nextRow := {
        Rs := [1 / 125, 21 / 1000, 41 / 1000, 11 / 200, 141 / 2000, 7 / 80, 213 / 2000, 63 / 500, 17 / 125],
        ds := [51 / 200000, 753 / 500000, 463 / 125000, 4939 / 1000000, 3293 / 500000, 4391 / 500000, 1171 / 100000, 7807 / 500000, 20819 / 1000000],
        B' := 3009 / 10,
        cert := { m := 601, r := 4 / 5, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 9), .pdd (531 / 20) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((2, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 7), .pdd (396 / 5) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((3, 8), .pdd (849 / 20) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((3, 9), .pdd (531 / 20) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 6), .pdd (1899 / 10) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((4, 7), .pdd (396 / 5) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((4, 8), .pdd (849 / 20) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 5), .pdd (2819 / 4) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((5, 6), .pdd (1899 / 10) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((5, 7), .pdd (396 / 5) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((5, 8), .dmax { m := 600, r := 0, t := 4 }),
        ((7, 4), .pdd (12543 / 2) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((7, 5), .pdd (2819 / 4) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((7, 6), .pdd (1899 / 10) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((8, 4), .pdd (12543 / 2) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((8, 5), .pdd (2819 / 4) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((9, 3), .pdd (3511861 / 10) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100),
        ((9, 4), .pdd (12543 / 2) { m := 627, r := 14 / 25, t := 6 } 314 1 22 100)
      ]
    },
    {
      lamPrev := 52368000000000000000000,
      nextRow := {
        Rs := [27 / 2000, 11 / 400, 41 / 1000, 11 / 200, 141 / 2000, 7 / 80, 213 / 2000, 129 / 1000, 313 / 2000],
        ds := [91 / 125000, 2293 / 1000000, 739 / 200000, 537 / 100000, 7773 / 1000000, 10733 / 1000000, 14729 / 1000000, 21173 / 1000000, 31373 / 1000000],
        B' := 2823 / 10,
        cert := { m := 564, r := 3 / 5, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 9), .pdd (107 / 20) { m := 601, r := 4 / 5, t := 6 } 301 0 0 1),
        ((2, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((8, 3), .pdd (11213 / 20) { m := 601, r := 4 / 5, t := 6 } 301 1 10 100),
        ((8, 4), .pdd (857 / 10) { m := 601, r := 4 / 5, t := 6 } 301 1 10 100),
        ((8, 5), .pdd (141 / 5) { m := 601, r := 4 / 5, t := 6 } 301 1 10 100),
        ((9, 3), .pdd (11213 / 20) { m := 601, r := 4 / 5, t := 6 } 301 1 10 100),
        ((9, 4), .pdd (857 / 10) { m := 601, r := 4 / 5, t := 6 } 301 1 10 100)
      ]
    }
  ]
}

theorem chainP52_13_i1_r3_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13
      NQ_thirteen_P52 facsBase13 B_tgt_thirteen_P52 (some B_mid_thirteen_W) caps_13_i1 chainP52_13_i1_r3 = true := by
  decide +kernel

def chainP52_13_i1_r4 : WIntervalChainRat := {
  r := 4,
  X := 36808200 / 11573,
  Dcell := 1089,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14, 2 / 21],
    ds := [3 / 25000, 89 / 200000, 19 / 20000, 349 / 200000, 303 / 100000, 207 / 40000, 8919 / 1000000, 15857 / 1000000],
    B' := 16749 / 50,
    cert := { m := 669, r := 24 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 5547300000000000000000000,
      nextRow := {
        Rs := [1 / 182, 27 / 2000, 7 / 250, 87 / 2000, 119 / 2000, 67 / 1000, 181 / 2000, 2 / 21],
        ds := [3 / 25000, 607 / 1000000, 601 / 250000, 1717 / 500000, 4579 / 1000000, 3053 / 500000, 4071 / 500000, 1357 / 125000],
        B' := 16091 / 50,
        cert := { m := 643, r := 16 / 25, t := 6 }
      },
      closures := [
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 9), .pdd (693 / 5) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((4, 8), .pdd (5607 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((5, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((5, 8), .pdd (5607 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((6, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((6, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((7, 5), .pdd (384061 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((7, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1)
      ]
    },
    {
      lamPrev := 732820000000000000000000,
      nextRow := {
        Rs := [1 / 125, 1 / 50, 3 / 80, 101 / 2000, 67 / 1000, 7 / 80, 187 / 2000, 63 / 500],
        ds := [51 / 200000, 671 / 500000, 3457 / 1000000, 461 / 100000, 6147 / 1000000, 2049 / 250000, 683 / 62500, 14253 / 500000],
        B' := 29547 / 100,
        cert := { m := 590, r := 47 / 50, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 8), .pdd (535 / 4) { m := 643, r := 16 / 25, t := 6 } 322 1 18 100),
        ((3, 9), .pdd (1451 / 20) { m := 643, r := 16 / 25, t := 6 } 322 1 18 100),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 7), .pdd (6049 / 20) { m := 643, r := 16 / 25, t := 6 } 322 1 18 100),
        ((4, 8), .pdd (535 / 4) { m := 643, r := 16 / 25, t := 6 } 322 1 18 100),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 6), .pdd (18959 / 20) { m := 643, r := 16 / 25, t := 6 } 322 1 18 100),
        ((5, 7), .pdd (6049 / 20) { m := 643, r := 16 / 25, t := 6 } 322 1 18 100),
        ((5, 8), .pdd (535 / 4) { m := 643, r := 16 / 25, t := 6 } 322 1 18 100),
        ((6, 5), .pdd (52597 / 10) { m := 643, r := 16 / 25, t := 6 } 322 1 18 100),
        ((6, 6), .pdd (18959 / 20) { m := 643, r := 16 / 25, t := 6 } 322 1 18 100),
        ((6, 7), .pdd (6049 / 20) { m := 643, r := 16 / 25, t := 6 } 322 1 18 100),
        ((7, 4), .pdd (365879 / 4) { m := 643, r := 16 / 25, t := 6 } 322 1 18 100),
        ((7, 5), .pdd (52597 / 10) { m := 643, r := 16 / 25, t := 6 } 322 1 18 100),
        ((7, 6), .pdd (18959 / 20) { m := 643, r := 16 / 25, t := 6 } 322 1 18 100),
        ((8, 4), .pdd (365879 / 4) { m := 643, r := 16 / 25, t := 6 } 322 1 18 100),
        ((8, 5), .pdd (52597 / 10) { m := 643, r := 16 / 25, t := 6 } 322 1 18 100)
      ]
    }
  ]
}

theorem chainP52_13_i1_r4_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13
      NQ_thirteen_P52 facsBase13 B_tgt_thirteen_P52 (some B_mid_thirteen_W) caps_13_i1 chainP52_13_i1_r4 = true := by
  decide +kernel

def chainP52_13_i1_r5 : WIntervalChainRat := {
  r := 5,
  X := 478506600 / 7583,
  Dcell := 14157,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56, 1 / 14],
    ds := [3 / 25000, 89 / 200000, 19 / 20000, 349 / 200000, 303 / 100000, 207 / 40000, 8919 / 1000000],
    B' := 16373 / 50,
    cert := { m := 654, r := 23 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 1143600000000000000000000,
      nextRow := {
        Rs := [7 / 1000, 37 / 2000, 73 / 2000, 101 / 2000, 67 / 1000, 81 / 1000, 181 / 2000],
        ds := [39 / 200000, 1171 / 1000000, 813 / 250000, 271 / 62500, 2891 / 500000, 771 / 100000, 257 / 25000],
        B' := 14819 / 50,
        cert := { m := 592, r := 19 / 25, t := 6 }
      },
      closures := [
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 10), .pdd (1603 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 8), .pdd (5607 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((3, 9), .pdd (693 / 5) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((4, 8), .pdd (5607 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((5, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((5, 8), .pdd (5607 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((6, 5), .pdd (384061 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((6, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((6, 7), .pdd (7171 / 10) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((7, 5), .pdd (384061 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1),
        ((7, 6), .pdd (53423 / 20) { m := 654, r := 0, t := 4 } 327 0 0 1)
      ]
    }
  ]
}

theorem chainP52_13_i1_r5_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13
      NQ_thirteen_P52 facsBase13 B_tgt_thirteen_P52 (some B_mid_thirteen_W) caps_13_i1 chainP52_13_i1_r5 = true := by
  decide +kernel

def chainP52_13_i1_r6 : WIntervalChainRat := {
  r := 6,
  X := 877262100 / 931,
  Dcell := 155727,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126, 3 / 56],
    ds := [3 / 25000, 89 / 200000, 19 / 20000, 349 / 200000, 303 / 100000, 207 / 40000],
    B' := 7859 / 25,
    cert := { m := 628, r := 18 / 25, t := 6 }
  },
  steps := [
    {
      lamPrev := 112190000000000000000000,
      nextRow := {
        Rs := [17 / 2000, 11 / 400, 41 / 1000, 11 / 200, 141 / 2000, 7 / 80],
        ds := [9 / 31250, 2733 / 1000000, 739 / 200000, 537 / 100000, 7773 / 1000000, 10733 / 1000000],
        B' := 26987 / 100,
        cert := { m := 539, r := 37 / 50, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 9), .pdd (571 / 20) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((2, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 7), .pdd (349 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((3, 8), .pdd (461 / 10) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((3, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 6), .pdd (853 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((4, 7), .pdd (349 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((4, 8), .pdd (461 / 10) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 5), .pdd (3259 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((5, 6), .pdd (853 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((5, 7), .pdd (349 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((5, 8), .dmax { m := 600, r := 0, t := 4 }),
        ((6, 5), .pdd (3259 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((6, 6), .pdd (853 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100),
        ((6, 7), .pdd (349 / 4) { m := 628, r := 18 / 25, t := 6 } 315 4 16 100)
      ]
    }
  ]
}

theorem chainP52_13_i1_r6_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13
      NQ_thirteen_P52 facsBase13 B_tgt_thirteen_P52 (some B_mid_thirteen_W) caps_13_i1 chainP52_13_i1_r6 = true := by
  decide +kernel

def chainP52_13_i1_r7 : WIntervalChainRat := {
  r := 7,
  X := 14968921500 / 679,
  Dcell := 2657205,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35, 5 / 126],
    ds := [3 / 25000, 89 / 200000, 19 / 20000, 349 / 200000, 303 / 100000],
    B' := 30063 / 100,
    cert := { m := 601, r := 13 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 9906600000000000000000,
      nextRow := {
        Rs := [27 / 2000, 11 / 400, 41 / 1000, 11 / 200, 141 / 2000],
        ds := [91 / 125000, 2293 / 1000000, 739 / 200000, 537 / 100000, 7773 / 1000000],
        B' := 256,
        cert := { m := 512, r := 0, t := 4 }
      },
      closures := [
        ((1, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 9), .pdd (103 / 20) { m := 601, r := 13 / 50, t := 6 } 301 1 37 100),
        ((2, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 7), .pdd (177 / 20) { m := 601, r := 13 / 50, t := 6 } 301 2 18 100),
        ((3, 8), .pdd (13 / 2) { m := 601, r := 13 / 50, t := 6 } 301 1 37 100),
        ((3, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 6), .pdd (137 / 10) { m := 601, r := 13 / 50, t := 6 } 301 1 37 100),
        ((4, 7), .pdd (177 / 20) { m := 601, r := 13 / 50, t := 6 } 301 2 18 100),
        ((4, 8), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((5, 5), .pdd (527 / 20) { m := 601, r := 13 / 50, t := 6 } 301 2 18 100),
        ((5, 6), .pdd (137 / 10) { m := 601, r := 13 / 50, t := 6 } 301 1 37 100),
        ((5, 7), .pdd (177 / 20) { m := 601, r := 13 / 50, t := 6 } 301 2 18 100),
        ((5, 8), .dmax { m := 600, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chainP52_13_i1_r7_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13
      NQ_thirteen_P52 facsBase13 B_tgt_thirteen_P52 (some B_mid_thirteen_W) caps_13_i1 chainP52_13_i1_r7 = true := by
  decide +kernel

def chainP52_13_i1_r8 : WIntervalChainRat := {
  r := 8,
  X := 27571698369800 / 2937,
  Dcell := 815730721,
  W_lo := 2,
  W_hi := 13 / 2,
  initRow := {
    Rs := [1 / 182, 1 / 84, 3 / 154, 1 / 35],
    ds := [3 / 25000, 89 / 200000, 19 / 20000, 349 / 200000],
    B' := 30229 / 100,
    cert := { m := 604, r := 29 / 50, t := 6 }
  },
  steps := [
    {
      lamPrev := 9214900000000000000000,
      nextRow := {
        Rs := [27 / 2000, 11 / 400, 41 / 1000, 11 / 200],
        ds := [91 / 125000, 2293 / 1000000, 739 / 200000, 537 / 100000],
        B' := 13189 / 50,
        cert := { m := 527, r := 14 / 25, t := 6 }
      },
      closures := [
        ((1, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((1, 12), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 9), .pdd (127 / 20) { m := 604, r := 29 / 50, t := 6 } 303 4 17 100),
        ((2, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((2, 11), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 7), .pdd (117 / 10) { m := 604, r := 29 / 50, t := 6 } 303 4 177 1000),
        ((3, 8), .pdd (33 / 4) { m := 604, r := 29 / 50, t := 6 } 303 4 177 1000),
        ((3, 9), .dmax { m := 600, r := 0, t := 4 }),
        ((3, 10), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 6), .pdd (191 / 10) { m := 604, r := 29 / 50, t := 6 } 303 8 88 1000),
        ((4, 7), .pdd (117 / 10) { m := 604, r := 29 / 50, t := 6 } 303 4 177 1000),
        ((4, 8), .dmax { m := 600, r := 0, t := 4 }),
        ((4, 9), .dmax { m := 600, r := 0, t := 4 })
      ]
    }
  ]
}

theorem chainP52_13_i1_r8_ok :
    checkWIntervalChainRat 13 (GcdShiftGen.dmaxTable 13) StagedCellsLow.sharpM_13
      NQ_thirteen_P52 facsBase13 B_tgt_thirteen_P52 (some B_mid_thirteen_W) caps_13_i1 chainP52_13_i1_r8 = true := by
  decide +kernel


private def chainOfThirteenP52 (iv : Bool) (c : Fin 6) : WIntervalChainRat :=
  match iv, c.1 with
  | false, 0 => chainP52_13_i0_r3
  | false, 1 => chainP52_13_i0_r4
  | false, 2 => chainP52_13_i0_r5
  | false, 3 => chainP52_13_i0_r6
  | false, 4 => chainP52_13_i0_r7
  | false, _ => chainP52_13_i0_r8
  | true,  0 => chainP52_13_i1_r3
  | true,  1 => chainP52_13_i1_r4
  | true,  2 => chainP52_13_i1_r5
  | true,  3 => chainP52_13_i1_r6
  | true,  4 => chainP52_13_i1_r7
  | true,  _ => chainP52_13_i1_r8

private theorem scCap13_le_rowCap :
    (∀ a, 4 ≤ a → a ≤ 13 → scCap13 3 a ≤ 81) ∧
    (∀ a, 5 ≤ a → a ≤ 13 → scCap13 4 a ≤ 1089) ∧
    (∀ a, 6 ≤ a → a ≤ 13 → scCap13 5 a ≤ 14157) ∧
    (∀ a, 7 ≤ a → a ≤ 13 → scCap13 6 a ≤ 155727) ∧
    (∀ a, 8 ≤ a → a ≤ 13 → scCap13 7 a ≤ 2657205) ∧
    (∀ a, 9 ≤ a → a ≤ 13 → scCap13 8 a ≤ 13 ^ 8) := by
  decide +kernel

/-- **End-to-End Prime-Carrying Multi-Rank `W`-Sliced `LonelyRunnerPosInt 13` Assembler
(`posInt_thirteen_multirank_W_of_primeDivs`):**
Instantiates `FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat` end-to-end on
`n = 13` (`k = 14`) with `D = 360360`, `52` primes `primesThirteenW_P52` (`ln(D · N_Q) = 300.39 > 300`),
combining:
- `FlagDispatch.exists_dual_basis_of_profile_partition_ge3` (`RelationCapsLow.rankR_det_le_scCap13`,
  ranks `r = 3..8` + overflow cell `r = 8, D = 13^8 = 815,730,721`),
- Two-phase `B_prior = some 327` (supplied unconditionally by `log_speedProd_lt_thirteen_multirank_W`),
- `ParallelClosureCert.pdd` (`PddWaste`, `N_Q > 1`, `facsBase13`) + `.dmax` across all `r = 3..8` cells,
- Mixed `MultiRankShapeCert.schurW` (global + `W_lo`-aware) and `MultiRankShapeCert.directW`,
- Sound `RppAllOKWRat 2` caps across all `0 ≤ s < j`.
ZERO `hcell₁`/`hcell₂`/`hcoloop`, ZERO `sorry`, ZERO `native_decide`, strictly standard axioms. -/
theorem posInt_thirteen_multirank_W_of_primeDivs
    (hprev : ∀ m < 13, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hprime_divs : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ primesThirteenW_P52.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt 13 ((1 : ℝ) / (13 + 1)) := by
  have hpc := StagedCells.checkPrimeCert_sound 360360 B_tgt_thirteen_P52 primesThirteenW_P52
    300 0 0 1 modulusThirteenW_P52 primesThirteenW_P52_primeCert_ok
  have hmod_eq : 360360 * NQ_thirteen_P52 = modulusThirteenW_P52 := by decide +kernel
  have hNQ : (∏ q ∈ primesThirteenW_P52.toFinset, q) = NQ_thirteen_P52 :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < 360360) (hpc.2.2.1.trans hmod_eq.symm)
  have hlog_ge : (B_tgt_thirteen_P52 : ℝ) ≤ Real.log ((360360 * NQ_thirteen_P52 : ℕ) : ℝ) := by
    rw [← hNQ]; exact hpc.2.2.2.le
  have hdvd_ce : ∀ v : Fin 13 → ℕ, IsCounterexample v → IsPrimitive v →
      360360 * NQ_thirteen_P52 ∣ speedProd v := fun v hv hprim => by
    rw [← hNQ]
    refine TorusRpp.mul_prod_dvd_of_dvd_coprime hpc.2.1 ?_ (hprime_divs v hv hprim)
    rw [← StagedCellsLow.baseLcm_13_eq]
    exact WeightedRounding.baseLcm_dvd_speedProd_of_isCounterexample hv
  have hδ3 : (3 : ℝ) ≤ rieszDelta 13 := by
    have h := rieszDelta_thirteen_ge; push_cast at h; linarith
  refine FlagDispatch.lonelyRunnerPosInt_of_w_sliced_multirank_chains_rat (n := 13) (M := 64)
    (by omega) hprev
    (D := 360360) (N_Q := NQ_thirteen_P52) (Q := primesThirteenW_P52.toFinset)
    (facs := facsBase13) (tab := GcdShiftGen.dmaxTable 13)
    (Mn := StagedCellsLow.sharpM_13) (B_tgt := B_tgt_thirteen_P52)
    (B_prior := some B_mid_thirteen_W)
    (by omega) hpc.2.1 hNQ checkDvdFacs_360360 hdvd_ce hlog_ge
    (fun v hv hprim Bp h => by cases h; exact log_speedProd_lt_thirteen_multirank_W hprev v hv hprim)
    GcdShiftGen.checkDmaxTable_13_ok
    (fun x hx0 hx1 => by
      simpa [Staged.speedWeight, WeightedRounding.speedWeight] using
        StagedCellsLow.sharpM_13_bound x hx0 hx1)
    [false, true]
    (fun iv => if !iv then 1 / 2 else 2)
    (fun iv => if !iv then 2 else 13 / 2)
    (fun iv => if !iv then caps_13_i0 else caps_13_i1)
    (fun _ => Fin 6)
    chainOfThirteenP52
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro w hw0 hw1
    by_cases hle : w ≤ 2
    · exact ⟨false, by simp, by norm_num; linarith, by norm_num; linarith⟩
    · exact ⟨true, by simp, by norm_num; linarith, by norm_num; linarith⟩
  · intro iv _ c
    rcases c with ⟨k, hk⟩
    cases iv <;> interval_cases k <;> exact ⟨rfl, rfl⟩
  · intro v hv _ iv _
    have hpart := FlagDispatch.exists_dual_basis_of_profile_partition_ge3
      (n := 13) (r_hi := 8) (by omega) hδ3
      scCap13 (13 ^ 8) (by decide) hprev hv
      (fun r a hr3 hr8 hra ha v_sub hv_pos hv_inj hriesz h_sub hh_O hh_li hh_mono hh_span hh_greedy hh_full => by
        obtain ⟨b, hb_li, hb_v, _, hb_det⟩ := rankR_det_le_scCap13 hr3 (by omega) hra ha
          hv_pos hv_inj hriesz hh_O hh_li hh_mono hh_span hh_greedy hh_full
        exact ⟨b, hb_li, hb_v, hb_det⟩)
    rcases hpart with ⟨r, a, _, h, hr3, hr8, hra, ha13, _, _, hh_li, hh_vZ, _, _, hdet⟩ | ⟨h, hh_li, hh_vZ, _, hdet⟩
    · have hrcap : scCap13 r a ≤ (chainOfThirteenP52 iv ⟨r - 3, by omega⟩).Dcell := by
        interval_cases r
        · cases iv <;> exact scCap13_le_rowCap.1 a hra ha13
        · cases iv <;> exact scCap13_le_rowCap.2.1 a hra ha13
        · cases iv <;> exact scCap13_le_rowCap.2.2.1 a hra ha13
        · cases iv <;> exact scCap13_le_rowCap.2.2.2.1 a hra ha13
        · cases iv <;> exact scCap13_le_rowCap.2.2.2.2.1 a hra ha13
        · cases iv <;> exact scCap13_le_rowCap.2.2.2.2.2 a hra ha13
      have hr_eq : (chainOfThirteenP52 iv ⟨r - 3, by omega⟩).r = r := by
        interval_cases r <;> cases iv <;> rfl
      refine ⟨⟨r - 3, by omega⟩, fun k => h (Fin.cast hr_eq k),
        hh_li.comp (Fin.cast hr_eq) (Fin.cast_injective hr_eq),
        fun k => hh_vZ (Fin.cast hr_eq k), ?_⟩
      have hM : ∀ {r' : ℕ} (heq : r' = r),
          ((Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ)) *
            (Matrix.of fun (k : Fin r') (s : Fin 13) => (h (Fin.cast heq k) s : ℝ))ᵀ).det =
          ((Matrix.of fun (k : Fin r) (s : Fin 13) => (h k s : ℝ)) *
            (Matrix.of fun (k : Fin r) (s : Fin 13) => (h k s : ℝ))ᵀ).det := by
        intro r' heq; cases heq; rfl
      rw [hM hr_eq]
      exact hdet.trans (by exact_mod_cast hrcap)
    · have hr_eq : (chainOfThirteenP52 iv ⟨5, by omega⟩).r = 8 := by cases iv <;> rfl
      have hDc_eq : (chainOfThirteenP52 iv ⟨5, by omega⟩).Dcell = 13 ^ 8 := by cases iv <;> rfl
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
    rcases c with ⟨k, hk⟩
    cases iv
    · interval_cases k
      · rw [show chainOfThirteenP52 false ⟨0, hk⟩ = chainP52_13_i0_r3 from rfl]; dsimp only [chainP52_13_i0_r3]
        exact MultiRankShapeCert.schurW (by omega) (27279 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r3 u' hu0 hu)
      · rw [show chainOfThirteenP52 false ⟨1, hk⟩ = chainP52_13_i0_r4 from rfl]; dsimp only [chainP52_13_i0_r4]
        exact MultiRankShapeCert.schurW (by omega) (20417 / 100) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r4 u' hu0 hu)
      · rw [show chainOfThirteenP52 false ⟨2, hk⟩ = chainP52_13_i0_r5 from rfl]; dsimp only [chainP52_13_i0_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r5 u' hu0 hu)
      · rw [show chainOfThirteenP52 false ⟨3, hk⟩ = chainP52_13_i0_r6 from rfl]; dsimp only [chainP52_13_i0_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r6 u' hu0 hu)
      · rw [show chainOfThirteenP52 false ⟨4, hk⟩ = chainP52_13_i0_r7 from rfl]; dsimp only [chainP52_13_i0_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r7 u' hu0 hu)
      · rw [show chainOfThirteenP52 false ⟨5, hk⟩ = chainP52_13_i0_r8 from rfl]; dsimp only [chainP52_13_i0_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r8 u' hu0 hu)
    · interval_cases k
      · rw [show chainOfThirteenP52 true ⟨0, hk⟩ = chainP52_13_i1_r3 from rfl]; dsimp only [chainP52_13_i1_r3]
        exact MultiRankShapeCert.directW (by omega) (10336 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := directW_13_r3_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOfThirteenP52 true ⟨1, hk⟩ = chainP52_13_i1_r4 from rfl]; dsimp only [chainP52_13_i1_r4]
        exact MultiRankShapeCert.schurW (by omega) (11573 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu hW => by
            have h := schurWJensen_13_r4_w2_1 u' hu0 hu hW
            simp only [Staged.speedWeight, shapeQ] at h ⊢
            exact le_trans (mul_le_mul_of_nonneg_right (by push_cast; norm_num)
              (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (hu i).1.le) _)) h)
      · rw [show chainOfThirteenP52 true ⟨2, hk⟩ = chainP52_13_i1_r5 from rfl]; dsimp only [chainP52_13_i1_r5]
        exact MultiRankShapeCert.schurW (by omega) (7583 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r5 u' hu0 hu)
      · rw [show chainOfThirteenP52 true ⟨3, hk⟩ = chainP52_13_i1_r6 from rfl]; dsimp only [chainP52_13_i1_r6]
        exact MultiRankShapeCert.schurW (by omega) (2793 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r6 u' hu0 hu)
      · rw [show chainOfThirteenP52 true ⟨4, hk⟩ = chainP52_13_i1_r7 from rfl]; dsimp only [chainP52_13_i1_r7]
        exact MultiRankShapeCert.schurW (by omega) (2037 / 25) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r7 u' hu0 hu)
      · rw [show chainOfThirteenP52 true ⟨5, hk⟩ = chainP52_13_i1_r8 from rfl]; dsimp only [chainP52_13_i1_r8]
        exact MultiRankShapeCert.schurW (by omega) (2937 / 50) (by norm_num) (by norm_num)
          (fun u' hu0 hu _ => by simpa [Staged.speedWeight, WeightedRounding.speedWeight, shapeQ] using schur_H_thirteen_r8 u' hu0 hu)
  · intro iv _ j hj1 hjle R hR0 hRle hcap_ne s hs
    cases iv
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_13_i0_ok j hj1 hjle R hR0
        (by simpa [caps_13_i0] using hRle) (by simpa [caps_13_i0] using hcap_ne) s hs
      simpa using h
    · have h := rppAllOKWRat_of_checkRatCapsNat caps_13_i1_ok j hj1 hjle R hR0
        (by simpa [caps_13_i1] using hRle) (by simpa [caps_13_i1] using hcap_ne) s hs
      simpa using h
  · intro iv _ c
    cases iv
    · fin_cases c
      · exact chainP52_13_i0_r3_ok
      · exact chainP52_13_i0_r4_ok
      · exact chainP52_13_i0_r5_ok
      · exact chainP52_13_i0_r6_ok
      · exact chainP52_13_i0_r7_ok
      · exact chainP52_13_i0_r8_ok
    · fin_cases c
      · exact chainP52_13_i1_r3_ok
      · exact chainP52_13_i1_r4_ok
      · exact chainP52_13_i1_r5_ok
      · exact chainP52_13_i1_r6_ok
      · exact chainP52_13_i1_r7_ok
      · exact chainP52_13_i1_r8_ok

end LonelyRunner.MultiRankWTest
